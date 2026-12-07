/-!
# The ballot: its state, its five transitions and what a run is

A ballot is one thread of state on chain: one output, identified by the ballot's
token, that every transition spends and recreates. This file models that thread
as a state machine. It gives

* the values, each a number under its own name;
* what is fixed before the ballot opens (`Setting`): the snapshot of voting
  power, the minimums, the passing rule, the deadlines, and the cryptography,
  seen only through the functions the guarantees need;
* the cryptographic premises (`Premises`), which every guarantee takes as a
  hypothesis;
* the checks the validators make (`Checks`), each a switch, so that a weakened
  rule drops exactly one check and every refutation is about the full rule
  minus one check;
* the five transitions as one function (`step`), and the runs it allows
  (`Reachable`).

The guarantees are stated in `Guarantees.lean`. A small instance that runs an
honest ballot, and one refutation for each check, is in `Toy.lean`.

What this model leaves out, on purpose:

* the ledger around the thread. That the ballot's token identifies one output at
  a time, and that spending it runs the ballot validator, are ledger premises
  named in the constitution; the model starts from the thread;
* who knows a lock secret. The model shows that each counted vote comes from a
  distinct registered lock; that only the registrants of a lock know its secret
  is a premise about people, not about the chain;
* secrecy. What an observer learns is not a property of this state machine;
* validity intervals. A transaction carries one time, `now`. A real transaction
  carries an interval: a check `now < deadline` reads its upper bound and a
  check `deadline ≤ now` its lower bound.
-/

namespace SecretBallot

/-! ## Values -/

/-- A DRep, by its credential. -/
abbrev DRep := Nat
/-- A lock: a commitment to a secret that only its registrants hold. -/
abbrev Lock := Nat
/-- The secret behind a lock. -/
abbrev Secret := Nat
/-- A used-ballot tag, computed from a lock secret and the ballot. -/
abbrev Tag := Nat
/-- A vote sealed to the ballot's key. -/
abbrev Sealed := Nat
/-- A proof, of a vote or of a close. The model never looks inside one. -/
abbrev Proof := Nat
/-- A point in time, as the ledger reads it from a transaction. -/
abbrev Time := Nat

inductive Choice
  | yes
  | no
  deriving DecidableEq, Repr

/-- What a sealed vote opens to under the ballot's key. -/
structure Opened where
  amount : Nat
  choice : Choice
  deriving DecidableEq, Repr

/-- The total amount of the opened votes for one choice. -/
def total (choice : Choice) (opened : List Opened) : Nat :=
  ((opened.filter (·.choice == choice)).map (·.amount)).sum

/-! ## What is fixed before the ballot opens -/

structure Setting where
  /-- Voting power at the snapshot epoch. The premise that this is the ledger's
  figure is named in the constitution; nothing on chain checks it. -/
  weight : DRep → Nat
  /-- Whether a credential is a registered DRep. The ledger answers this when it
  accepts a DRep update certificate. -/
  isDRep : DRep → Bool
  /-- The least weight a lock may carry. -/
  minLockWeight : Nat
  /-- The least registered weight for voting to open. -/
  quorum : Nat
  /-- The passing rule: yes passes when `yes > 0` and
  `passNumerator * (yes + no) ≤ passDenominator * yes`. Two thirds is `2` and
  `3`. -/
  passNumerator : Nat
  passDenominator : Nat
  registrationEnd : Time
  votingEnd : Time
  closeEnd : Time
  /-- The lock a secret gives. `Premises.commitBinds` is the premise about it. -/
  commit : Secret → Lock
  /-- The used-ballot tag a secret gives, for this ballot. -/
  tagOf : Secret → Tag
  /-- What a sealed vote opens to under the ballot's secret key, when it opens. -/
  opens : Sealed → Option Opened
  /-- The vote proof check. It sees the registry as each lock with its weight,
  the tag and the sealed vote. -/
  voteVerifies : List (Lock × Nat) → Tag → Sealed → Proof → Bool
  /-- The closing proof check. It sees the sealed votes and the outcome. -/
  closeVerifies : List Sealed → Bool → Proof → Bool

/-- Whether yes and no totals pass. -/
def Setting.passes (S : Setting) (yes no : Nat) : Bool :=
  decide (0 < yes) && decide (S.passNumerator * (yes + no) ≤ S.passDenominator * yes)

/-- The voting power of a list of DReps, read from the snapshot. -/
def Setting.snapshotWeight (S : Setting) (members : List DRep) : Nat :=
  (members.map S.weight).sum

/-! ## The cryptographic premises -/

/-- What the guarantees assume of the cryptography.

* `commitBinds`: a lock opens to one secret (binding, idealised as
  injectivity).
* `voteSound`: a verified vote proof has a witness. Some registered lock, at
  index `i`, commits to a secret `s`; the tag is the tag of `s`; the sealed vote
  opens; its amount is within that lock's weight. This is knowledge soundness of
  the vote circuit together with the verifiable encryption.
* `closeSound`: a verified closing proof has a witness. Every sealed vote opens,
  and the outcome is the passing rule applied to the totals. This is knowledge
  soundness of the closing circuit. -/
structure Premises (S : Setting) : Prop where
  commitBinds : ∀ s s', S.commit s = S.commit s' → s = s'
  voteSound : ∀ registry tag sealed proof,
    S.voteVerifies registry tag sealed proof = true →
    ∃ (i : Nat) (lock : Lock) (weight : Nat) (s : Secret) (o : Opened),
      registry[i]? = some (lock, weight) ∧ lock = S.commit s ∧ tag = S.tagOf s ∧
      S.opens sealed = some o ∧ o.amount ≤ weight
  closeSound : ∀ sealed passed proof,
    S.closeVerifies sealed passed proof = true →
    ∃ opened, sealed.mapM S.opens = some opened ∧
      passed = S.passes (total .yes opened) (total .no opened)

/-! ## The state of the thread -/

inductive Phase
  | registration
  | voting
  /-- Closed with an outcome. Only this phase mints the result token. -/
  | closed (passed : Bool)
  /-- Registration ended below the quorum. -/
  | dead
  /-- Voting ended and nobody closed in time. -/
  | expired
  deriving DecidableEq, Repr

/-- One registration: its members, their lock and their weight. A single DRep
registers alone; small DReps may register together as one lock. -/
structure Registration where
  members : List DRep
  lock : Lock
  weight : Nat
  deriving DecidableEq, Repr

structure Ballot where
  phase : Phase
  registry : List Registration
  /-- The used-ballot tags, in the order their votes arrived. -/
  tags : List Tag
  /-- The sealed votes, in the same order. -/
  votes : List Sealed
  deriving DecidableEq, Repr

/-- The ballot as the proposal opens it. -/
def Ballot.initial : Ballot :=
  { phase := .registration, registry := [], tags := [], votes := [] }

/-- Whether a DRep is already a member of some registration. -/
def Ballot.registered (b : Ballot) (d : DRep) : Bool :=
  b.registry.any (·.members.contains d)

/-- The total registered weight. -/
def Ballot.registeredWeight (b : Ballot) : Nat :=
  (b.registry.map (·.weight)).sum

/-- The registry as the vote proof sees it. -/
def Ballot.publicRegistry (b : Ballot) : List (Lock × Nat) :=
  b.registry.map fun r => (r.lock, r.weight)

/-- Whether a list repeats no element. -/
def noRepeats : List Nat → Bool
  | [] => true
  | x :: rest => !rest.contains x && noRepeats rest

/-! ## The transitions -/

inductive Action
  /-- Register `members` under `lock`. `certified` lists the DReps whose update
  certificate the transaction carries; the ledger accepted each only for a
  registered DRep whose credential witnessed it. `claimedWeight` is the weight
  the registrant states, which the validator checks against the snapshot. -/
  | register (members : List DRep) (lock : Lock) (certified : List DRep) (claimedWeight : Nat)
  /-- End registration. Anyone may submit it. -/
  | openVoting
  /-- Cast a vote: a tag, a sealed vote and its proof. Nothing names the voter. -/
  | vote (tag : Tag) (sealed : Sealed) (proof : Proof)
  /-- Close with an outcome. `claimedVotes` are the sealed votes the proof is
  about, which the validator checks against the votes held by the ballot. -/
  | close (passed : Bool) (claimedVotes : List Sealed) (proof : Proof)
  /-- Record that nobody closed in time. Anyone may submit it. -/
  | expire
  deriving DecidableEq, Repr

/-- The checks the validators make. `full` makes all of them. A weakened rule
switches exactly one off. -/
structure Checks where
  /-- Every member is a registered DRep whose certificate the transaction carries. -/
  membersCertified : Bool := true
  /-- No member is already in another registration. -/
  membersNotYetRegistered : Bool := true
  /-- No member appears twice in the same registration. -/
  membersDistinct : Bool := true
  /-- The claimed weight is the members' snapshot weight. -/
  weightFromSnapshot : Bool := true
  /-- The lock carries at least the minimum weight. -/
  lockMeetsMinimum : Bool := true
  /-- Voting opens only when the registered weight reaches the quorum. -/
  quorumChecked : Bool := true
  /-- The vote's tag is not already recorded. -/
  tagUnused : Bool := true
  /-- The vote proof verifies against the registry. -/
  voteProofChecked : Bool := true
  /-- The close is about exactly the votes the ballot holds. -/
  closeOverRecordedVotes : Bool := true
  /-- The closing proof verifies. -/
  closeProofChecked : Bool := true
  deriving DecidableEq, Repr

def Checks.full : Checks := {}

/-- Whether a registration is accepted. -/
def registerAccepted (S : Setting) (C : Checks) (b : Ballot) (now : Time)
    (members : List DRep) (certified : List DRep) (claimedWeight : Nat) : Bool :=
  b.phase == .registration && decide (now < S.registrationEnd) && !members.isEmpty &&
  (!C.membersCertified || members.all fun d => S.isDRep d && certified.contains d) &&
  (!C.membersNotYetRegistered || members.all fun d => !b.registered d) &&
  (!C.membersDistinct || noRepeats members) &&
  (!C.weightFromSnapshot || claimedWeight == S.snapshotWeight members) &&
  (!C.lockMeetsMinimum || decide (S.minLockWeight ≤ claimedWeight))

/-- Whether a vote is accepted. -/
def voteAccepted (S : Setting) (C : Checks) (b : Ballot) (now : Time)
    (tag : Tag) (sealed : Sealed) (proof : Proof) : Bool :=
  b.phase == .voting && decide (now < S.votingEnd) &&
  (!C.tagUnused || !b.tags.contains tag) &&
  (!C.voteProofChecked || S.voteVerifies b.publicRegistry tag sealed proof)

/-- Whether a close is accepted. -/
def closeAccepted (S : Setting) (C : Checks) (b : Ballot) (now : Time)
    (passed : Bool) (claimedVotes : List Sealed) (proof : Proof) : Bool :=
  b.phase == .voting && decide (S.votingEnd ≤ now) && decide (now < S.closeEnd) &&
  (!C.closeOverRecordedVotes || claimedVotes == b.votes) &&
  (!C.closeProofChecked || S.closeVerifies claimedVotes passed proof)

/-- One transition of the ballot thread, under the checks `C`, by a transaction
at time `now`. `none` means the validator refuses it. -/
def step (S : Setting) (C : Checks) (b : Ballot) (now : Time) : Action → Option Ballot
  | .register members lock certified claimedWeight =>
    if registerAccepted S C b now members certified claimedWeight then
      some { b with registry := b.registry ++ [⟨members, lock, claimedWeight⟩] }
    else none
  | .openVoting =>
    if b.phase == .registration && decide (S.registrationEnd ≤ now) then
      if !C.quorumChecked || decide (S.quorum ≤ b.registeredWeight) then
        some { b with phase := .voting }
      else some { b with phase := .dead }
    else none
  | .vote tag sealed proof =>
    if voteAccepted S C b now tag sealed proof then
      some { b with tags := b.tags ++ [tag], votes := b.votes ++ [sealed] }
    else none
  | .close passed claimedVotes proof =>
    if closeAccepted S C b now passed claimedVotes proof then
      some { b with phase := .closed passed }
    else none
  | .expire =>
    if b.phase == .voting && decide (S.closeEnd ≤ now) then
      some { b with phase := .expired }
    else none

/-- The states a ballot reaches from its opening, under the checks `C`. -/
inductive Reachable (S : Setting) (C : Checks) : Ballot → Prop
  | initial : Reachable S C Ballot.initial
  | step {b b' : Ballot} {now : Time} {a : Action} :
      Reachable S C b → step S C b now a = some b' → Reachable S C b'

/-- Runs a list of timed actions from the opening, stopping at the first refusal. -/
def run (S : Setting) (C : Checks) : List (Time × Action) → Option Ballot :=
  List.foldlM (fun b (now, a) => step S C b now a) Ballot.initial

/-- Whether the thread can no longer move. -/
def Phase.terminal : Phase → Bool
  | .closed _ | .dead | .expired => true
  | .registration | .voting => false

end SecretBallot
