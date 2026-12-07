# Secret DRep ballot: design

Status: design stage. The constitution is in `.specify/memory/constitution.md` and the
model in `lean/SecretBallot/`. Nothing else is built.

## What it is

A ballot in which registered DReps vote with their voting power, where:

- nobody learns who voted or how;
- only the outcome (pass or fail) is published, never the totals;
- the outcome is an output on chain, carrying a token, that other contracts can
  read and act on.

Native DRep voting cannot do this: votes are public, and a ratified action
changes ledger state without leaving anything a contract can reference.

## Motivating application (not part of the build)

Disbursements from treasury contracts. Ada leaves Cardano's treasury only
through a public governance action; once it sits in a treasury contract, each
disbursement could require a passed secret ballot on the team's progress. The
money is allocated but cannot be taken out without convincing the DReps.

This fits the treasury contracts used by the Amaru treasury without changing
them: a permission is a `MultisigScript`, whose `Script { script_hash }`
variant is satisfied by a zero-ada withdrawal from that script. A ballot
result checker script can therefore be part of a `disburse` permission, for
example `AllOf [Script(checker), AtLeast 2 of signers]`. Permissions are fixed
at deployment, so this applies to new deployments or new scopes. The DReps who
approve the funding withdrawal publicly also approve the rule.

The ballot system is built for itself; this is one use it should serve.

## Flow

1. **Proposal.** The proposer opens the ballot with:
   - a fresh public key for this ballot only;
   - the epoch of the weight snapshot and its signed root;
   - the minimum registered weight for the ballot to proceed;
   - deadlines for registration, voting and closing;
   - a deposit, lost if the ballot is not closed by its deadline;
   - the fingerprint of what is being voted on (for a disbursement: the
     payment and the hash of the progress report).
2. **Registration (public).** A DRep who wants to take part publishes a lock
   (a commitment to a secret only the DRep holds). The transaction carries:
   - a DRep update certificate, so the ledger itself confirms the DRep is
     registered and signed;
   - the DRep's entry in the weight snapshot with an inclusion proof, checked
     by the contract.
   The registry records (lock, weight). Small DReps may register together as
   one lock whose weight is the sum of theirs, casting one shared vote.
   If the registered weight does not reach the minimum, the ballot dies. Not
   registering is how DReps kill a spam ballot.
3. **Voting (anonymous).** The DRep's machine makes one proof stating:
   - I hold the secret of one lock in the registry (without saying which);
   - its weight is w, and my amount v is at most w;
   - this used-ballot tag is computed from my secret and this ballot's number;
   - this sealed vote opens, under the ballot key, to (v, yes or no).
   The transaction spends the ballot output and recreates it with the tag and
   sealed vote added. The contract refuses a tag already present. The fee must
   be paid from funds not traceable to the DRep.
4. **Close.** The proposer opens every sealed vote and proves that pass or
   fail follows from exactly the sealed votes in the ballot output. The
   closing transaction mints the result token on an output holding the
   ballot, the proposal fingerprint and the outcome. The proposer then
   destroys the key.
5. **Use.** A contract reads the result output by reference, or consumes it
   when the result must be used once (a disbursement).

## Decisions taken

| Decision | Reason |
|---|---|
| The running tally is hidden until the close | a visible tally would influence later votes |
| Only pass or fail is published | weights are public and mostly unique, so exact totals let anyone work out who voted how |
| Individual votes are never opened | publishing the key would expose each vote, and timing would link votes to DReps |
| Votes sealed to the proposer, who proves the outcome | reuses the fixed-key construction of milestone 1; additive encryption to a locked box forces a curve the proofs handle badly and makes large totals impractical to open |
| The proposer is trusted for secrecy only | the closing proof makes a false result impossible; a leak of votes cannot be proven or punished |
| The proposer must be neutral, never the team being judged | the proposer sees each vote's amount, which often identifies the DRep |
| Registration per ballot, public | taking part is a public signal; not taking part kills spam ballots |
| The minimum is measured in weight, not in number of DReps | fake low-stake DReps can neither kill nor revive a ballot |
| A DRep may vote with any amount up to its weight | also hides the weight from the proposer when below the full amount |
| Linear weights | any flatter curve rewards splitting stake across DReps; whales can split, popular DReps holding others' delegation cannot |
| One ballot output | a few hundred DReps fit easily; splitting the state is only needed for direct stake-holder voting |

## Dependencies

- **cardano-verifiable-encryption:** encryption to a key proven inside the
  circuit (Jubjub, Poseidon), the on-chain proof verifier, the release and
  check machinery, the Lean-first method.
- **cardano-stake-csmt:** per-epoch stake roots with on-chain inclusion proofs;
  its epic #39 adds signed roots and an offline verifier, and leaves out the
  ballot and completeness, which this design supplies. Missing: a DRep voting
  power tree (its HTTP spec states no DRep endpoints today).
- **CIP-179 and Tessera:** CIP-179 (on-chain surveys, status Proposed) has a
  tagged submission mode (0 public, 1 sealed with drand) where a secret ballot
  could be tag 2, and reserves unknown map keys for future fields. Tessera
  implements it, with deadline weight snapshots and a verifier anyone can run.
  Its sealed mode is a delayed public vote: every answer becomes public next
  to its responder after the drand round.
  https://github.com/cardano-foundation/CIPs/tree/master/CIP-0179
  https://github.com/cardano-foundation/Tessera

## Numbers (mainnet, Koios, epoch 672)

| | DReps |
|---|---|
| Ever registered | 1,698 |
| Registered now | 1,046 |
| With voting power at epoch 671, excluding the two predefined | 842 |
| At least 100k ada | 388 |
| At least 1M ada | 170 |
| Holding half of all voting power (about 5.4 billion ada) | 10 |
| Holding 90% | 58 |

## To check before relying on

- The DRep update certificate: the DRep must repeat its current metadata link
  or it is replaced, and the certificate counts as DRep activity. Confirm both
  on preprod.

## Open

- A committee holding the ballot key jointly and computing pass or fail
  without any member seeing totals or votes, in place of the trusted proposer.
- Coalition discipline: a DRep can prove its vote to a coalition leader (a
  receipt). Allowing re-votes would defeat receipts, but tags are public, so a
  re-vote is visible.
- Direct stake-holder voting: many small states merged into one, an on-chain
  sorted list of tags for one vote per voter, and a Poseidon version of the
  stake tree for anonymous proofs inside the circuit (the current tree uses
  Blake2b, which is far too expensive inside a proof).
- Whether this becomes a CIP-179 submission mode, and how the on-chain ballot
  output relates to CIP-179's metadata-only records.
- Milestone 2 (one-time keys through checkpoints) is not needed here; each
  ballot uses a fresh key. Whether to park it is the operator's decision.
