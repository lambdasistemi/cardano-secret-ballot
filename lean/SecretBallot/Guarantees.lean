import SecretBallot.Ballot

/-!
# What a ballot guarantees

The statements a contract reading a result relies on, under the full checks.
Every statement holds for every reachable ballot. Those about votes and outcomes
also take the cryptographic premises.

Stage: statements, awaiting independent review. The guarantees are marked
`sorry` until the statements are accepted; `Toy.lean` shows each antecedent
reachable and refutes each statement once its check is switched off.
-/

namespace SecretBallot

/-! ## Runs -/

theorem foldlM_step_reachable (S : Setting) (C : Checks) :
    ∀ (actions : List (Time × Action)) (b b' : Ballot), Reachable S C b →
      List.foldlM (fun b (now, a) => step S C b now a) b actions = some b' →
      Reachable S C b'
  | [], b, b', hb, h => by
    simp [List.foldlM] at h
    exact h ▸ hb
  | (now, a) :: rest, b, b', hb, h => by
    simp only [List.foldlM] at h
    cases hs : step S C b now a with
    | none => simp [hs] at h
    | some b₁ =>
      rw [hs] at h
      exact foldlM_step_reachable S C rest b₁ b' (Reachable.step hb hs) h

/-- A run that is accepted ends in a reachable ballot. -/
theorem run_reachable {S : Setting} {C : Checks} {actions : List (Time × Action)} {b : Ballot}
    (h : run S C actions = some b) : Reachable S C b :=
  foldlM_step_reachable S C actions Ballot.initial b Reachable.initial h

/-! ## Registration -/

/-- Every registration is made of registered DReps, carries exactly their
snapshot weight, and meets the minimum. -/
theorem every_registration_is_certified_and_weighed (S : Setting) (b : Ballot)
    (h : Reachable S Checks.full b) :
    ∀ r ∈ b.registry,
      r.members ≠ [] ∧ (∀ d ∈ r.members, S.isDRep d = true) ∧
      r.weight = S.snapshotWeight r.members ∧ S.minLockWeight ≤ r.weight := by
  sorry

/-- No DRep is counted twice: across all registrations, each member appears
once. -/
theorem each_drep_registered_once (S : Setting) (b : Ballot)
    (h : Reachable S Checks.full b) :
    (b.registry.flatMap (·.members)).Nodup := by
  sorry

/-- Once registration has ended without the ballot dying, the registered weight
reached the quorum. -/
theorem quorum_before_voting (S : Setting) (b : Ballot)
    (h : Reachable S Checks.full b)
    (hRegistering : b.phase ≠ .registration) (hDead : b.phase ≠ .dead) :
    S.quorum ≤ b.registeredWeight := by
  sorry

/-! ## Votes -/

/-- Each recorded vote comes from a distinct registered lock and stays within
that lock's weight. `owner j` is the index in the registry of the lock behind
the `j`-th vote; no two votes share an owner. -/
theorem one_vote_per_lock (S : Setting) (hPremises : Premises S) (b : Ballot)
    (h : Reachable S Checks.full b) :
    ∃ owner : Nat → Nat,
      (∀ j sealed, b.votes[j]? = some sealed →
        ∃ r o, b.registry[owner j]? = some r ∧ S.opens sealed = some o ∧ o.amount ≤ r.weight) ∧
      (∀ j k, j < b.votes.length → k < b.votes.length → owner j = owner k → j = k) := by
  sorry

/-- Every recorded vote opens, and the amounts voted add up to at most the
registered weight. -/
theorem votes_within_registered_weight (S : Setting) (hPremises : Premises S) (b : Ballot)
    (h : Reachable S Checks.full b) :
    ∃ opened, b.votes.mapM S.opens = some opened ∧
      (opened.map (·.amount)).sum ≤ b.registeredWeight := by
  sorry

/-! ## The outcome -/

/-- A closed ballot's outcome is the passing rule applied to the totals of
exactly the votes it holds. -/
theorem outcome_is_the_votes_outcome (S : Setting) (hPremises : Premises S) (b : Ballot)
    (h : Reachable S Checks.full b) (passed : Bool) (hClosed : b.phase = .closed passed) :
    ∃ opened, b.votes.mapM S.opens = some opened ∧
      passed = S.passes (total .yes opened) (total .no opened) := by
  sorry

/-- A closed, dead or expired ballot accepts no further transition. -/
theorem terminal_is_final (S : Setting) (b : Ballot)
    (hTerminal : b.phase.terminal = true) :
    ∀ now a, step S Checks.full b now a = none := by
  sorry

end SecretBallot
