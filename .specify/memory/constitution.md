# Cardano secret ballot constitution

A proposer asks the DReps of Cardano a yes-or-no question. DReps who choose to take part
register in public, then vote in secret with up to their voting power. At the close only
the outcome, passed or failed, is published, as an output on chain carrying a result token
that any contract can read. Nobody learns who voted or how. The proposer, who holds the
ballot's key, learns the amount and choice of each vote but not who cast it.

A contract that reads a result token wants to rely on one statement: this outcome follows
from the votes recorded in this ballot, each cast by a distinct registered participant,
each within that participant's voting power at the snapshot. Lean proves that statement
under named premises. Secrecy is a different kind of claim: it is about what an observer
can learn, not about what the chain accepts, and Lean does not prove it. No part of the
project may present either guarantee without its premises, or present a result checked in
Lean as a released command.

The ballot is the product. Applications that act on its result, such as a treasury
contract that releases a payment only after a passed ballot, are examples the ballot must
serve. They are not built here.

## 1. Lean defines the behaviour

The [specification in Lean](../../lean/SecretBallot/) governs the circuits, the
validators, the off-chain tools, the generated test vectors and the documentation.
Repair any code that contradicts clear Lean. Before relying on a detail that Lean leaves
to an implementation, document the gap, the choice made and how it will be checked.

**Why.** Proposers, DReps and the contracts that read a result must rely on the same
meaning of a ballot, whichever tool they use.

**Check.** For each changed outcome, identify the Lean revision and definition and check
the corresponding accepted and refused cases. If Lean is wrong, ambiguous or incomplete
for that outcome, hold acceptance. Give the maintainer a user story with the starting
conditions, the action, the observed or competing outcomes and the decision needed.
After the ruling, correct Lean and its proofs first, align the written expectations and
change the implementation last.

## 2. The written record comes first

The project's purpose, specifications, user documentation and acceptance criteria take
precedence over implementation. Before writing code, describe what the user must be able
to observe. Every pull request includes its user-facing documentation in the same diff.
If time runs short, deliver a smaller implementation and keep the record of the full
requirement and of what remains open.

**Why.** A clear record lets a contributor rebuild the code. Code alone cannot recover the
user's need, the alternatives considered or the reasons for a decision.

**Check.** Read the acceptance criteria from the user's perspective, then compare them
with the evidence and documentation in the pull request. Mark deferred behaviour as open.

## 3. Name every premise

For each guarantee, list every assumption, the component that must honour it and any
idealisation in Lean.

| What the guarantee uses | What must be established or assumed |
|---|---|
| The ballot is one thread of state | Lean takes Cardano's ledger rules as named premises: the ballot's token identifies one output at a time, spending that output runs the ballot validator, and a reference input stays unspent. |
| A registrant is a registered DRep who agreed | The ledger accepts a DRep update certificate only for a registered DRep whose credential witnessed the transaction. The registration validator requires one certificate for each member of a lock. |
| The weights are the ledger's | The snapshot root is the root of the DRep voting power of the stated epoch. Nothing on chain checks it. The project names who signs the root and how anyone recomputes it. |
| A lock belongs to whoever registered it | A lock commits to one secret, and only the registrants hold it. Lean treats binding as injectivity. Losing or sharing a lock secret transfers the vote. |
| One vote per lock | The used-ballot tag is computed from the lock secret and the ballot, so one secret gives one tag. With binding locks, two votes from one lock carry the same tag, and the validator refuses a recorded tag. |
| A verified vote proof has a witness | Knowledge soundness of the vote circuit, which depends on a trustworthy setup. Honest voters also rely on its completeness. |
| A sealed vote opens to one amount and choice | Decryption under the ballot key is a function, and the vote proof binds the sealed vote to what it opens to. This rests on the verifiable encryption of `cardano-verifiable-encryption` and its premises. |
| The published outcome is the outcome of the votes | Knowledge soundness of the closing circuit, over exactly the sealed votes held by the ballot output. |
| Nobody learns who voted | Not proved in Lean. It rests on the zero-knowledge property of the vote proof, on the hiding of the lock commitment and of the tag, and on the voter paying fees from funds that cannot be traced to them. |
| Only the proposer learns amounts and choices | Not proved in Lean. It rests on the security of the encryption and on the proposer keeping the ballot key secret and destroying it after the close. A leak cannot be detected. |

**Why.** A proof of what the chain accepts establishes correctness under its premises.
Secrecy requires evidence about what an observer can learn.

**Check.** Trace every published soundness or secrecy claim to its evidence and state its
limits. Report a measurement only after running it, alongside the exact command that
produced it.

## 4. Say who learns what

Every design page, release and tool states what becomes public, what the proposer learns
and what nobody learns, at each step: proposal, registration, vote, close and use of the
result.

| | Public | Proposer | Nobody |
|---|---|---|---|
| Registration | each registrant, its lock and its weight | the same | |
| Vote | that a vote was cast, its tag, its sealed contents, its time | its amount and choice | which registrant cast it |
| Close | the outcome | the totals | |

Exact totals are never published: weights are public and mostly distinct, so totals let
anyone work out who voted how. A change that publishes anything more, such as a margin or
a percentage, is a change to this principle.

**Why.** Secrecy fails through what is published next to the result, not through the
result itself.

**Check.** For each change, compare what the transactions and the tools publish against
this table.

## 5. Show why each check is necessary

For each constraint group of each circuit, and for each check of each validator, give a
counterexample in Lean that satisfies the rest yet lets a false outcome, a second vote, a
vote beyond a weight or a vote from outside the registry through.

**Why.** A proof covers only the constraints written into the circuit, and a validator
only the checks written into it.

**Check.** Pair each Lean counterexample with an implementation test for the same
violation. Show that the implementation refuses it and accepts the corresponding honest
case.

## 6. Govern the trusted setup

Reuse compatible phase 1 parameters from a public ceremony, or document the alternative
and its trust. Run phase 2 once per circuit version and publish its transcripts, with at
least one contributor every relying party trusts to discard their secret.

**Development keys.** Until a ceremony has run, test-network prereleases may ship keys
from a single-machine development setup. Every such release, its notes and every tool
that loads the keys say plainly: development keys, test networks only, whoever ran the
setup could forge votes and outcomes. No mainnet release ships development keys.

**Why.** Soundness depends on the setup secret staying unknown. A changed circuit needs a
fresh phase 2.

**Check.** Before release, verify the transcripts and trace each verification key used
on chain to the exact circuit and phase 1 parameters.

## 7. Build in Rust and Aiken, on the verifiable encryption

Circuits, the prover, the off-chain tools and the test vectors are Rust, with arkworks,
over the BLS12-381 scalar field, using Poseidon inside circuits. Validators are Aiken.
The encryption of a vote to the ballot key reuses `cardano-verifiable-encryption`
through a pinned version, never a copy. A defect found there is repaired there.

**Why.** One construction of the encryption, checked once, serves every product built on
it.

**Check.** The dependency is pinned by revision and its version is named in each release.
No file duplicates code that the dependency provides.

## 8. Keep on-chain work minimal and measure it

Validators check what the chain must check: the ballot's phase and deadlines, the
certificates and weights of a registration, an unused tag, a verified proof and the
result token's single mint. Everything else stays off chain.

**Why.** Every check costs every voter, and a ballot that cannot fit its transactions
cannot be used.

**Check.** Before each release, measure every validator's execution cost and publish its
steps and memory with the inputs, revision and command used.

## 9. See every check fail

A gate, test or check counts as evidence only once a deliberate break has made it fail
for the intended reason. Lean proofs contain no `sorry`, except statements marked as
awaiting proof during a design stage, which no release relies on. Print and inspect the
axioms of every main theorem with `#print axioms`.

**Why.** A passing theorem can survive a mistaken definition if its statement is too weak
to tell the intended behaviour apart.

**Check.** Record the deliberate break, the observed failure and the passing run after
restoring the original.

## 10. Write for the reader

Use plain language throughout the repository. Open each page with the reader's story. Use
descriptive names for files, examples and concepts. Avoid coined abbreviations and opaque
identifiers. Show structures with diagrams. Record decisions with the alternatives
rejected and the reason for each.

**Why.** A DRep deciding whether to vote, and an author deciding whether a contract may
rely on a result, both need to understand how the pieces fit and why.

**Check.** Read each opening from the intended reader's perspective and check that each
decision explains its alternatives.

## 11. Deliver through reviewed pull requests

File one issue per pull request and assign it to a milestone. All changes to `main` go
through pull requests. Sign every commit and follow Conventional Commits. Define
continuous integration checks in Nix and require every hosted check for merge. Merge with
a merge commit. Direct pushes to `main` and rebase-merges are prohibited.

**Why.** The milestone and issue explain the change. The merge commit preserves the signed
commits that passed review, and Nix makes the hosted checks reproducible.

**Check.** Before merging, verify the linked issue and milestone, commit signatures and
messages, and the required status and result of every hosted check on the proposed
revision.

## Governance and amendments

The maintainer amends this constitution through a pull request. Each amendment records
the reason, the affected principles and the guidance that must change with them, and
increments the version. An incompatible change raises the major version, a new or
expanded principle the minor version and a clarification the patch version.

**Version 1.0.0** · Drafted 2026-12-07
