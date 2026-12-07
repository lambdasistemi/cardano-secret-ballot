import SecretBallot.Guarantees

/-!
# A small ballot, run honestly and with one check missing at a time

Three DReps hold 50, 30 and 20 at the snapshot; a fourth credential holds 30 but
is not a registered DRep. A lock needs 25, voting needs 60 registered, and yes
passes with more than half. The cryptography is replaced by arithmetic that
keeps the premises true:

* a lock is its secret, and the tag of a secret is the secret plus 1000;
* a sealed number `c` opens to the amount `c / 2`, yes when `c` is even;
* a vote proof is the voter's secret, accepted when some registered lock is that
  secret, the tag matches and the amount is within the lock's weight;
* a closing proof is accepted when the outcome is the passing rule applied to
  the opened votes.

The honest run registers DRep 1 alone under lock 7, and DReps 2 and 3 together
under lock 9; opens voting; casts 40 yes from lock 7 and 30 no from lock 9; and
closes as passed.

Then each check of `Checks` is switched off in turn, and a run under the
weakened rule reaches a ballot that breaks a guarantee of `Guarantees.lean`,
while the premises still hold.
-/

namespace SecretBallot.Toy

open SecretBallot

def weight : DRep → Nat
  | 1 => 50
  | 2 => 30
  | 3 => 20
  | 4 => 30
  | _ => 0

def isDRep (d : DRep) : Bool := d == 1 || d == 2 || d == 3

def opens (c : Sealed) : Option Opened :=
  some ⟨c / 2, if c % 2 == 0 then .yes else .no⟩

def passes (yes no : Nat) : Bool :=
  decide (0 < yes) && decide (1 * (yes + no) ≤ 2 * yes)

def voteVerifies (registry : List (Lock × Nat)) (tag : Tag) (sealed : Sealed)
    (proof : Proof) : Bool :=
  registry.any (fun (lock, w) => lock == proof && decide (sealed / 2 ≤ w)) && tag == proof + 1000

def closeVerifies (votes : List Sealed) (passed : Bool) (_ : Proof) : Bool :=
  match votes.mapM opens with
  | some opened => passed == passes (total .yes opened) (total .no opened)
  | none => false

def setting : Setting where
  weight := weight
  isDRep := isDRep
  minLockWeight := 25
  quorum := 60
  passNumerator := 1
  passDenominator := 2
  registrationEnd := 10
  votingEnd := 20
  closeEnd := 30
  commit := id
  tagOf := (· + 1000)
  opens := opens
  voteVerifies := voteVerifies
  closeVerifies := closeVerifies

/-! ## The premises hold -/

theorem premises : Premises setting where
  commitBinds := fun _ _ h => h
  voteSound := by
    intro registry tag sealed proof h
    simp only [setting, voteVerifies, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨lock, w⟩, hMem, hLock, hWithin⟩, hTag⟩ := h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hMem
    exact ⟨i, lock, w, proof, _, hi, hLock, hTag, rfl, hWithin⟩
  closeSound := by
    intro sealed passed proof h
    simp only [setting, closeVerifies] at h
    split at h
    · rename_i opened hOpened
      refine ⟨opened, hOpened, ?_⟩
      simpa [setting, Setting.passes, passes] using h
    · simp at h

/-! ## The honest run -/

def honest : List (Time × Action) :=
  [ (1, .register [1] 7 [1] 50)
  , (2, .register [2, 3] 9 [2, 3] 50)
  , (10, .openVoting)
  , (11, .vote 1007 80 7)
  , (12, .vote 1009 61 9)
  , (20, .close true [80, 61] 0) ]

def honestEnd : Ballot :=
  { phase := .closed true
    registry := [⟨[1], 7, 50⟩, ⟨[2, 3], 9, 50⟩]
    tags := [1007, 1009]
    votes := [80, 61] }

theorem honest_run_passes : run setting Checks.full honest = some honestEnd := by decide

/-- Every step of the honest run is reachable, so every antecedent of the
guarantees is met by a real ballot: registrations, a coalition lock, open
voting, two votes, a passed close. -/
theorem honest_end_reachable : Reachable setting Checks.full honestEnd :=
  run_reachable honest_run_passes

/-- A ballot that registers too little dies at the end of registration. -/
theorem too_little_registered_dies :
    (run setting Checks.full [(1, .register [2] 5 [2] 30), (10, .openVoting)]).map (·.phase)
      = some .dead := by decide

/-- After the close deadline, a ballot nobody closed expires. -/
theorem unclosed_ballot_expires :
    (run setting Checks.full
      [(1, .register [1] 7 [1] 50), (2, .register [2] 8 [2] 30), (10, .openVoting),
       (30, .expire)]).map (·.phase) = some .expired := by decide

/-- A second vote from the same lock is refused. -/
theorem second_vote_refused :
    run setting Checks.full
      [(1, .register [1] 7 [1] 50), (2, .register [2] 8 [2] 30), (10, .openVoting),
       (11, .vote 1007 80 7), (12, .vote 1007 20 7)] = none := by decide

/-! ## One check missing at a time -/

/-- Without the certificate check, a credential that is not a DRep registers. -/
theorem without_certificates_a_non_drep_registers :
    ∃ b, Reachable setting { Checks.full with membersCertified := false } b ∧
      ∃ r ∈ b.registry, ∃ d ∈ r.members, setting.isDRep d = false :=
  ⟨_, run_reachable (b := ⟨.registration, [⟨[4], 4, 30⟩], [], []⟩)
      (actions := [(1, .register [4] 4 [] 30)]) (by decide),
    ⟨[4], 4, 30⟩, by simp, 4, by simp, by decide⟩

/-- Without the check against earlier registrations, one DRep registers twice. -/
theorem without_earlier_registration_check_a_drep_registers_twice :
    ∃ b, Reachable setting { Checks.full with membersNotYetRegistered := false } b ∧
      ¬ (b.registry.flatMap (·.members)).Nodup :=
  ⟨_, run_reachable (b := ⟨.registration, [⟨[1], 7, 50⟩, ⟨[1], 8, 50⟩], [], []⟩)
      (actions := [(1, .register [1] 7 [1] 50), (2, .register [1] 8 [1] 50)]) (by decide),
    by decide⟩

/-- Without the check for repeated members, one DRep's weight counts twice in
one registration. -/
theorem without_distinct_members_a_weight_counts_twice :
    ∃ b, Reachable setting { Checks.full with membersDistinct := false } b ∧
      ¬ (b.registry.flatMap (·.members)).Nodup :=
  ⟨_, run_reachable (b := ⟨.registration, [⟨[2, 2], 6, 60⟩], [], []⟩)
      (actions := [(1, .register [2, 2] 6 [2] 60)]) (by decide),
    by decide⟩

/-- Without the snapshot check, a registrant states any weight. -/
theorem without_snapshot_check_a_weight_is_invented :
    ∃ b, Reachable setting { Checks.full with weightFromSnapshot := false } b ∧
      ∃ r ∈ b.registry, r.weight ≠ setting.snapshotWeight r.members :=
  ⟨_, run_reachable (b := ⟨.registration, [⟨[3], 3, 1000⟩], [], []⟩)
      (actions := [(1, .register [3] 3 [3] 1000)]) (by decide),
    ⟨[3], 3, 1000⟩, by simp, by decide⟩

/-- Without the minimum, a lock below it registers. -/
theorem without_minimum_a_light_lock_registers :
    ∃ b, Reachable setting { Checks.full with lockMeetsMinimum := false } b ∧
      ∃ r ∈ b.registry, r.weight < setting.minLockWeight :=
  ⟨_, run_reachable (b := ⟨.registration, [⟨[3], 3, 20⟩], [], []⟩)
      (actions := [(1, .register [3] 3 [3] 20)]) (by decide),
    ⟨[3], 3, 20⟩, by simp, by decide⟩

/-- Without the quorum check, voting opens below the quorum. -/
theorem without_quorum_voting_opens_below_it :
    ∃ b, Reachable setting { Checks.full with quorumChecked := false } b ∧
      b.phase = .voting ∧ b.registeredWeight < setting.quorum :=
  ⟨_, run_reachable (b := ⟨.voting, [⟨[2], 2, 30⟩], [], []⟩)
      (actions := [(1, .register [2] 2 [2] 30), (10, .openVoting)]) (by decide),
    rfl, by decide⟩

/-- Without the tag check, one lock votes twice and the amounts exceed the
registered weight. -/
theorem without_tag_check_a_lock_votes_twice :
    ∃ b, Reachable setting { Checks.full with tagUnused := false } b ∧
      ∀ opened, b.votes.mapM setting.opens = some opened →
        b.registeredWeight < (opened.map (·.amount)).sum :=
  ⟨_, run_reachable
      (b := ⟨.voting, [⟨[1], 7, 50⟩, ⟨[2], 8, 30⟩], [1007, 1007], [100, 100]⟩)
      (actions := [(1, .register [1] 7 [1] 50), (2, .register [2] 8 [2] 30), (10, .openVoting),
        (11, .vote 1007 100 7), (12, .vote 1007 100 7)]) (by decide),
    by
      intro opened h
      simp only [setting, opens, List.mapM, List.mapM.loop] at h
      cases h
      decide⟩

/-- Without the vote proof check, a vote from no registered lock is counted. -/
theorem without_vote_proof_an_unregistered_vote_counts :
    ∃ b, Reachable setting { Checks.full with voteProofChecked := false } b ∧
      ∀ opened, b.votes.mapM setting.opens = some opened →
        b.registeredWeight < (opened.map (·.amount)).sum :=
  ⟨_, run_reachable
      (b := ⟨.voting, [⟨[1], 7, 50⟩, ⟨[2], 8, 30⟩], [5555], [1000]⟩)
      (actions := [(1, .register [1] 7 [1] 50), (2, .register [2] 8 [2] 30), (10, .openVoting),
        (11, .vote 5555 1000 0)]) (by decide),
    by
      intro opened h
      simp only [setting, opens, List.mapM, List.mapM.loop] at h
      cases h
      decide⟩

/-- Without the check that the close is about the recorded votes, a close over a
chosen subset of the votes passes a ballot the votes fail. -/
theorem without_recorded_votes_check_a_close_drops_votes :
    ∃ b, Reachable setting { Checks.full with closeOverRecordedVotes := false } b ∧
      b.phase = .closed true ∧
      ∀ opened, b.votes.mapM setting.opens = some opened →
        setting.passes (total .yes opened) (total .no opened) = false :=
  ⟨_, run_reachable
      (b := ⟨.closed true, [⟨[1], 7, 50⟩, ⟨[2, 3], 9, 50⟩], [1007, 1009], [80, 101]⟩)
      (actions := [(1, .register [1] 7 [1] 50), (2, .register [2, 3] 9 [2, 3] 50),
        (10, .openVoting), (11, .vote 1007 80 7), (12, .vote 1009 101 9),
        (20, .close true [80] 0)]) (by decide),
    rfl, by
      intro opened h
      simp only [setting, opens, List.mapM, List.mapM.loop] at h
      cases h
      decide⟩

/-- Without the closing proof check, the proposer announces the wrong outcome. -/
theorem without_closing_proof_the_outcome_is_announced :
    ∃ b, Reachable setting { Checks.full with closeProofChecked := false } b ∧
      b.phase = .closed true ∧
      ∀ opened, b.votes.mapM setting.opens = some opened →
        setting.passes (total .yes opened) (total .no opened) = false :=
  ⟨_, run_reachable
      (b := ⟨.closed true, [⟨[1], 7, 50⟩, ⟨[2, 3], 9, 50⟩], [1007, 1009], [80, 101]⟩)
      (actions := [(1, .register [1] 7 [1] 50), (2, .register [2, 3] 9 [2, 3] 50),
        (10, .openVoting), (11, .vote 1007 80 7), (12, .vote 1009 101 9),
        (20, .close true [80, 101] 0)]) (by decide),
    rfl, by
      intro opened h
      simp only [setting, opens, List.mapM, List.mapM.loop] at h
      cases h
      decide⟩

end SecretBallot.Toy
