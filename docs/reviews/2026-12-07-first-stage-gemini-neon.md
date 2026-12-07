# Review of the first design stage: Gemini 4 Neon

Reviewed revision: the commit that drafted the constitution, the design and the Lean model. Read-only run of `agy -p --model gemini-4-neon-high --mode plan`, with the files inlined.

Here is an independent review of the design, constitution, and Lean model, organized by your six questions with the most serious issues first in each section.

---

### 1. Guarantees that are narrower than their names, vacuous, or miss what a consuming contract needs

1. **`every_registration_is_certified_and_weighed` proves nothing about certification or DRep consent (`lean/SecretBallot/Guarantees.lean:43-48`).**
   The theorem only concludes `S.isDRep d = true` — that `d` is a registered DRep in `Setting`, not that `d` witnessed the registration transaction (`certified.contains d` in `Ballot.lean:238`). Because `Ballot` does not record `certified` and `Reachable` erases the `Action` trace, an implementation that checks only snapshot membership (`S.isDRep d`) and completely forgets to verify the DRep's witness/certificate would still satisfy **every theorem in `Guarantees.lean`**, yet would let an attacker register any DRep under the attacker's own lock and steal their voting power. Even `Toy.lean:135-140` (`without_certificates_a_non_drep_registers`) misses this: it bundles `S.isDRep` and `certified.contains` into one switch (`membersCertified`) and only exhibits a non-DRep (`4`), never a real DRep registered without consent.

2. **A ballot can pass with 1 lovelace of `yes` votes (`lean/SecretBallot/Ballot.lean:105-106`, `Guarantees.lean:59-63, 90-94`).**
   `quorum_before_voting` only bounds `b.registeredWeight`, while `Setting.passes` only checks `0 < yes` and `passNumerator * (yes + no) ≤ passDenominator * yes` over *cast* votes. Once registration quorum is met, if all other DReps abstain (or are griefed out of the single ballot UTxO), a single vote of `1` lovelace `yes` and `0` `no` passes the ballot. A treasury contract reading a result token almost certainly expects either a **voting-turnout quorum** (`minTurnout ≤ yes + no`) or abstentions counted against passing (`passNumerator * registeredWeight ≤ passDenominator * yes`, matching CIP-1694's active-stake model).

3. **Result-token spoofability: nothing connects a result token to the ballot's governance parameters (`docs/design.md:64-66`, `Ballot.lean:73-103`, `Guarantees.lean:90-94`).**
   `design.md:64-66` states the result output holds *"the ballot, the proposal fingerprint and the outcome."* If that is all a consuming contract checks, any attacker can open a parallel ballot with the **same `proposalFingerprint`**, set `quorum = 1`, `passNumerator = 1, passDenominator = 1000`, a 1-slot voting window, or a fabricated `snapshotRoot`, pass it themselves, and mint a legitimate result token to drain a treasury contract. Because `Setting` is fixed externally in `Ballot.lean` rather than carried in the state and result datum, `Guarantees.lean` never models:
   - that the result token is minted at most once and only on `.voting → .closed passed`;
   - that immutable parameters (`snapshotRoot`, `epoch`, `quorum`, `passNumerator/passDenominator`, `minLockWeight`, deadlines, `ballotKey`, `proposalFingerprint`) remain unchanged across all transitions and are exposed in the result datum for the consumer to verify.

4. **Off-by-one in `Setting.passes` vs the stated rule (`Ballot.lean:84-88, 105-106`, `Toy.lean:7-8, 43-44, 60-61`).**
   `Toy.lean:7-8` says *"yes passes with more than half"*, but `Setting.passes` uses `≤` (`1 * (yes + no) ≤ 2 * yes`), which passes an exact 50–50 tie (`yes = 50, no = 50`). Worse, `Setting` has no well-formedness constraint on `passNumerator` / `passDenominator` (if `passDenominator = 0` and `passNumerator = 0`, any `yes > 0` passes) or on deadline ordering (`registrationEnd < votingEnd < closeEnd`).

5. **No combined end-to-end theorem, and no theorems about phase ordering, deadlines, or registry/vote immutability (`Guarantees.lean:39-100`).**
   `constitution.md:9-11` says Lean proves one statement for a contract reading a result token, but `Guarantees.lean` leaves the pieces disconnected and states **zero** theorems about time (`now`, `registrationEnd`, `votingEnd`, `closeEnd`), about `registry` being frozen once voting starts, or about `votes` being frozen once voting ends.

---

### 2. Premises that are wrong, missing, or stronger than needed

1. **Missing key-binding and subgroup validity premises for verifiable encryption (`Ballot.lean:97-102, 125-135`, `constitution.md:64-66`).**
   `voteVerifies` (`Ballot.lean:100`) and `closeVerifies` (`Ballot.lean:102`) do not take the ballot's public key `pk` (or `ballotId`, or `passNumerator/passDenominator`) as public inputs. In reality:
   - `closeVerifies` must prove `sk` corresponds to the exact `pk` opened with the ballot, and `voteVerifies` must encrypt to that same `pk`.
   - `pk` **must be checked to lie in the prime-order subgroup of Jubjub** (cofactor 8). A malicious proposer who supplies a torsion point or identity point either makes every vote trivially decryptable by everyone, or breaks decryption consistency (`sk · R ≠ r · pk` when `pk` has a torsion component) so honest votes become undecryptable and closing fails.
   - `opens` assumes perfect decryption correctness (every ciphertext accepted by the vote circuit decrypts to the exact witness `(amount, choice)`), which requires the encryption scheme to have zero decoding ambiguity and to be key-committing.

2. **Missing field-arithmetic range-bound premises (`Ballot.lean:62-69, 105-106, 131-135`).**
   The Lean model uses unbounded `Nat`, while the circuits run over the BLS12-381 scalar field `Fr`. Both circuits need explicit range checks (e.g., 64-bit lovelace amounts and bounded numerator/denominator) so neither `o.amount ≤ weight`, `total`, nor `passNumerator * (yes + no) ≤ passDenominator * yes` can wrap modulo `|Fr|`. This is an essential premise not mentioned in `Ballot.lean` or `constitution.md`.

3. **Missing domain separation and ballot-binding premises (`Ballot.lean:92-95, 126`, `constitution.md:62-63`).**
   - `tagOf : Secret → Tag` omits `ballotId`. If the circuit does not bind `ballotId` into `tagOf`, a DRep reusing a secret across ballots gets linked across ballots.
   - `commit : Secret → Lock` is modeled as injective (`commitBinds`), with no separate blinding randomness. That means `Secret` must have full cryptographic entropy (CSPRNG-generated) for `Lock` to be hiding; if a DRep derives `Secret` from a low-entropy source, `Lock` is dictionary-attackable. And `commit` and `tagOf` must be domain-separated.

4. **Contradictory snapshot-root premise (`constitution.md:61`, `design.md:39`).**
   `constitution.md:61` says *"Nothing on chain checks it. The project names who signs the root and how anyone recomputes it."* If nothing on chain checks the signature on the root, then signing it gives zero protection to a consuming contract against a fake ballot with a fake root. If a validator *does* check the signature against an oracle key, then that oracle key is a trusted third party that must be named as a soundness premise (along with epoch freshness so an ancient snapshot cannot be replayed).

5. **False claim: *"The proposer is trusted for secrecy only"* (`design.md:79`, `constitution.md:68`).**
   The proposer is also a **single point of trust for liveness**. Nobody else has `sk`, so nobody else can produce the closing proof. If the proposer disappears, loses `sk`, or is bribed to withhold, the ballot expires with no result.

6. **Missing network-layer and transaction-validity-interval premises (`constitution.md:67`, `Ballot.lean:32-34`).**
   - Voter anonymity (`constitution.md:67`) also depends on IP/relay/mempool unlinkability and on avoiding timing correlation (not just untraceable fee UTxOs).
   - Validity-interval checks (`Ballot.lean:32-34`) must explicitly reject unbounded endpoints (`NegInfinity` / `PosInfinity`) and handle inclusive vs exclusive slot bounds so a transaction at `votingEnd` cannot straddle voting and closing.

---

### 3. Checks the validators need that the model lacks, and attacks the model cannot express

#### Missing validator checks
- **Ballot initialization & one-shot thread token:** Mint the ballot thread token once (consuming a seed UTxO), verify initial state `Ballot.initial`, valid `pk` (Jubjub prime-order subgroup), sane parameters (`registrationEnd < votingEnd < closeEnd`, `0 < passNumerator ≤ passDenominator`, `minLockWeight`, `quorum`), valid snapshot-root signature/epoch, and locked proposer deposit.
- **Parameter & state preservation on every transition:** Verify every immutable ballot parameter is unchanged in the continuing output, `registry` does not change outside `.register`, `tags`/`votes` do not change outside `.vote`, and no value/tokens are leaked.
- **Result-token minting policy:** Mint quantity `1` *only* on `.voting → .closed passed`, burn/retire the ballot thread token on terminal transitions, and put **all governance parameters** (not just `ballotId`, `proposalFingerprint`, `passed`) into the result datum.
- **Hardcoded checks missing from `Checks` (`Ballot.lean:209-230`):** Phase guards, deadline guards, and `!members.isEmpty` are hardcoded outside `Checks` and have no refutations in `Toy.lean`.
- **Upper bound on `openVoting` (`Ballot.lean:265-270`):** `openVoting` only checks `S.registrationEnd ≤ now`, with no upper bound. It can be called after `votingEnd` (transitioning straight to `.voting` with zero votes, followed immediately by `.close false`), letting a proposer recover their deposit without voting ever happening (if nobody else called `openVoting`). Also `.expire` (`Ballot.lean:279-282`) cannot fire from `.registration`, forcing an unnecessary `openVoting` + `expire` two-step.
- **Lock uniqueness (`Ballot.lean:235-242`):** `registerAccepted` allows two registrations to submit the exact same `Lock`. While `commitBinds` + `tagUnused` still prevents two votes, duplicate locks are a footgun if any circuit/Merkle tree/off-chain map indexes by `Lock` (a second registrant could overwrite the first's weight).
- **Maximum lock/vote capacity (`N_max`):** If the closing Groth16 circuit has a fixed maximum vote count `N_max`, `register` must cap `b.registry.length ≤ N_max`; otherwise exceeding `N_max` makes closing impossible and permanently bricks the ballot.
- **Deposit routing on `.closed` / `.dead` / `.expired`:** On `.expired`, the slashed deposit must go to an unspendable/treasury/burn destination — *not* to the transaction submitter, or the proposer calls `.expire` themselves and recovers their own deposit. Behavior on `.dead` is also unspecified.

#### Attacks the model cannot express
- **16 KB `maxTxSize` & Plutus budget bricking (Sybil registration bloat):** Storing `List Registration` + `List Tag` + `List Sealed` in one ballot UTxO datum (`Ballot.lean:158-165`, `design.md:85`) exceeds Cardano's 16 KB transaction limit at roughly **80–100 DReps** (~75 B per registration + 32 B per tag + ~64–96 B per ciphertext = ~180–200 B per voter, before CBOR overhead and proof data). Worse, passing `List (Lock × Nat)` and `List Sealed` as raw public inputs to Groth16 verifiers on chain (`Ballot.lean:100, 102`) will blow past Plutus CPU/memory budgets. An attacker who registers many small locks (at `minLockWeight`) can intentionally push the datum over 16 KB and freeze the ballot.
- **Proposer real-time snooping & selective abort:** Because each vote is sealed to the proposer's static `pk` and lands on chain during voting, the proposer decrypts votes **as they arrive**, knows the running tally in real time (contradicting `design.md:75`), identifies large DReps from their unique vote amounts (`design.md:80, 114`), and can selectively withhold `.close` whenever the outcome goes against their interest (losing only their deposit — which could be tiny compared to a treasury disbursement).
- **Single-UTxO contention & deadline griefing:** Only one transaction can spend the ballot UTxO per block (~20s) without mempool chaining. Concurrent voters near `votingEnd` will collide and drop; combined with the lack of turnout quorum, an attacker who gets one tiny `yes` vote in early and congests the UTxO can force a pass.
- **Result-output griefing (`design.md:68-69`):** Allowing *"a contract [to] consume [the result output] when the result must be used once"* without restricting *who* can consume it lets anyone burn the result output before the treasury contract uses it, and breaks any second contract expecting to read it by reference.
- **Untraceable-fee privacy collapse (`design.md:62`, `constitution.md:67`):** Cardano has no shielded pool. Asking DReps to pay fees from "untraceable funds" means most voters will link themselves via UTxO funding graphs.
- **Coalition lock betrayal:** Because a coalition lock (`design.md:51-52`, `Ballot.lean:150-156`) uses a single shared secret, any member who knows it can unilaterally front-run the rest of the coalition and spend the coalition's entire voting power, and all members can spot `tagOf s` on chain.

---

### 4. Design choices I disagree with, with alternatives

1. **Single ballot datum holding raw `registry`, `tags`, and `votes` lists (`design.md:85`, `Ballot.lean:100, 102, 158-165`).**
   - *Why I disagree:* Hits Cardano's 16 KB tx limit well below the 170–388 active DReps in `design.md:112-113`, and makes on-chain Groth16 public-input verification infeasible.
   - *Alternative:* Store only a **32-byte Poseidon `registryRoot`** and a **32-byte Poseidon rolling `votesHash`** in the datum (posting ciphertexts in tx redeemers/metadata for the proposer to fetch off-chain), so `voteVerifies` and `closeVerifies` take O(1) public inputs. For non-membership (`tags` and `registered` DReps), use a sorted linked list of UTxOs (already noted in `design.md:130-131` for direct voting) — which also avoids 16 KB bloat and reduces UTxO contention. Also consider **batched closing proofs** (proving e.g. 32 votes per tx into a committed accumulator) instead of one monolithic `N_max` closing circuit, removing both the hard voter cap and giant Phase 2 ceremony size.

2. **Requiring a Conway `UpdateDRep` certificate to register (`design.md:47-48, 119-121`, `constitution.md:60`).**
   - *Why I disagree:* It mutates global Conway ledger state for a third-party ballot, artificially resets DRep inactivity timers, complicates multi-DRep coalition transactions, and creates a severe mainnet footgun: omitting or mistyping the DRep's current metadata anchor silently **wipes their on-chain DRep metadata**.
   - *Alternative:* You already verify snapshot inclusion against the epoch's DRep voting-power tree — that proves the credential was a registered DRep at the snapshot epoch. To prove consent, simply require the DRep credential to witness the transaction directly (`extra_signatories` for key DReps, zero-ada `withdrawals` for script DReps — the exact pattern `design.md:27` already uses).

3. **Single trusted proposer decrypting every individual vote (`design.md:78-80`, `constitution.md:6-7`).**
   - *Why I disagree:* Breaks anonymity for the top 10–58 DReps who hold 50–90% of voting power (`design.md:114-115`), forces DReps to sacrifice voting power (`amount < weight`) just to hide from the proposer, leaks the running tally to the proposer during voting, and creates a single point of liveness failure (withholding). The objection to additive homomorphic encryption in `design.md:78` (*"forces a curve the proofs handle badly and makes large totals impractical to open"*) is overstated.
   - *Alternative:* **Twisted ElGamal on Jubjub** (the exact SNARK-friendly curve `cardano-verifiable-encryption` already uses!) is additively homomorphic. Quantizing voting power to e.g. 1k–10k ada units (or splitting into 20-bit limbs) makes opening the final aggregate trivial via BSGS, and a `t`-of-`n` committee holding the key means **no individual vote is ever decrypted** and no single party can see the running tally or withhold the close. (If you intentionally keep the single proposer for a v1 prototype, say plainly that top DReps are *not* anonymous to the proposer and the proposer can abort the ballot.)

4. **Requiring voters to self-fund untraceable fee UTxOs (`design.md:62`, `constitution.md:67`).**
   - *Why I disagree:* Impractical on Cardano and the #1 way real users will deanonymize themselves.
   - *Alternative:* Notice that a `.vote` transaction requires **no signature from the voter** — only `(tag, sealed, proof)`. Design for **fee-paying relayers** (e.g., reimbursed a fixed fee from a proposer-funded fee pool in the ballot UTxO) so DReps submit their proof off-chain to a relayer/mixnet and never touch their own ADA during voting.

5. **Allowing consuming contracts to spend/consume the result output (`design.md:68-69`).**
   - *Why I disagree:* Unprotected consumption enables DoS and breaks multi-contract composition.
   - *Alternative:* Make the result output **permanently unspendable (reference-only)**, and put one-time replay protection in the consuming contract (e.g., recording spent `ballotId`s or binding each disbursement nonce into `proposalFingerprint`).

6. **Shared-secret coalition locks in v1 (`design.md:51-52`, `Ballot.lean:150-156`).**
   - *Why I disagree:* Adds non-trivial complexity (`members: List DRep`, `membersDistinct`, multi-DRep atomic tx coordination) while offering zero cryptographic protection against a coalition partner casting the vote unilaterally.
   - *Alternative:* Drop coalition locks from v1 (1 DRep = 1 lock, with a reasonable `minLockWeight`) until there is a real user need.

---

### 5. Problems in the constitution (`.specify/memory/constitution.md`)

1. **Direct contradiction on whether the proposer learns who voted (`constitution.md:6-7, 86` vs `design.md:76, 80, 114`).**
   Lines 6–7 claim the proposer learns amount and choice *"but not who cast it"*, and the Principle 4 table (line 86) puts *"which registrant cast it"* under **Nobody**. Yet `design.md:80` admits *"the proposer sees each vote's amount, which often identifies the DRep"*. Principle 4's table cannot put voter identity under `Nobody` while giving `amount` to the `Proposer`.

2. **Principle 4 table is incomplete and inaccurate (`constitution.md:79-87`).**
   Line 80 promises coverage of *"proposal, registration, vote, close and use of the result"*, but the table omits `Proposal` and `Use of the result`. It also omits:
   - under `Vote → Public`: the **count of votes cast** (which leaks voter choice when turnout is 1 or very small);
   - under `Vote → Proposer`: the **live running tally** during voting and the candidate set `{DRep | weight ≥ amount}`;
   - a distinction between *"known only to the voter/registrants"* and *"known to nobody"* (currently `Registration → Nobody` and `Close → Nobody` are blank).

3. **Principle 3 omits critical premises and contradicts `design.md` (`constitution.md:57-68`).**
   - Line 61 (*"Nothing on chain checks it. The project names who signs the root"*) conflicts with `design.md:39` (*"its signed root"*) — clarify whether the signature is verified on chain (creating an oracle trust premise) or off chain (requiring consumer contracts to check `snapshotRoot` explicitly).
   - Missing rows: liveness/non-withholding trust in the proposer, Jubjub subgroup validity of `pk`, field-arithmetic range bounds, ballot/parameter binding in both circuits, and network-layer anonymity.

4. **Principle 5 contradicts the current Lean model (`constitution.md:99-110` vs `Ballot.lean`, `Toy.lean`).**
   Line 101 demands a Lean counterexample *"for each constraint group of each circuit, and for each check of each validator."* Right now, `Ballot.lean` treats both circuits as opaque boolean functions (`voteVerifies`, `closeVerifies`) with zero constraint-group breakdown, omits switches for deadlines/phases/non-empty members, and does not test missing certificates for real DReps. Either enrich the Lean model to match Principle 5, or narrow Principle 5 to what Lean actually models and put circuit-constraint ablation in Rust tests.

5. **Missing principles for Liveness/Economics and Consumer-Contract Parameter Integrity.**
   The constitution thoroughly governs soundness, secrecy, trusted setup, and on-chain cost, but has no principle governing **withholding/griefing/deposit economics** or requiring **result tokens to commit all governance parameters** so downstream contracts cannot be spoofed.

---

### 6. The cheapest next steps (in order)

1. **Fix the Lean specification *before* proving the `sorry`s (~1–2 days).**
   - Record witness/certification in the model (or prove over traces) so `every_registration_is_certified_and_weighed` actually proves consent, and split `isDRep` vs `witnessed` in `Checks` and `Toy.lean`.
   - Add a **turnout requirement** (or abstention-as-no) and fix `Setting.passes` strict vs non-strict inequality + `Setting` well-formedness (`registrationEnd < votingEnd < closeEnd`, valid ratio).
   - Add the **single combined theorem** for a closed ballot, add switches/refutations for phase/deadline/non-empty/unique-lock/capacity checks, add explicit `(ballotId, pk, registryRoot, votesHash, passRatio)` inputs to `voteVerifies`/`closeVerifies`, and model the **result output datum** with all immutable governance parameters.
   - Then fill the `sorry` proofs and inspect `#print axioms`.

2. **Run a 1-day Cardano sizing & budget calculation before designing circuits.**
   - Size the ballot datum, tx bytes (against the 16 KB limit), and Plutus verification budget for 50, 150, and 400 DReps.
   - Commit to compact `registryRoot` + rolling `votesHash` in the datum, pick the non-membership structure for `tags` / `registered` DReps, and decide between a fixed-`N_max` closing circuit vs batched closing proofs.

3. **Close the four architectural forks explicitly before writing code.**
   - *Proposer privacy & liveness:* Either honestly downgrade the constitution's claims for v1 (admitting proposer sees running tally, can identify large DReps, and can withhold), or adopt threshold Jubjub twisted ElGamal (homomorphic tallying).
   - *Registration witness:* Switch from `UpdateDRep` to snapshot inclusion + `extra_signatories` / zero-ada withdrawal (or test `UpdateDRep` anchor retention on preprod immediately if keeping it).
   - *Result lifecycle:* Lock result outputs as reference-only (unspendable) and document replay protection for consumers.
   - *Voter fees & deposit slashing:* Add fee-relayer support for `.vote` txs and specify an unspendable/treasury sink for expired deposits.

4. **Update `.specify/memory/constitution.md` and `docs/design.md` together (~0.5 day).**
   - Resolve the `Nobody` vs `Proposer` contradiction, complete the Principle 4 table, add the missing Principle 3 premises, align Principle 5 with the Lean/Rust boundary, and add consumer-parameter and liveness/deposit rules.
