# Cardano secret ballot

A ballot in which registered DReps vote in secret with up to their voting power, and only
the outcome, passed or failed, is published, as an output on chain that any contract can
read.

Stage: design. Read the [constitution](.specify/memory/constitution.md), the
[design](docs/design.md) and the [model in Lean](lean/SecretBallot/).

It builds on
[cardano-verifiable-encryption](https://github.com/lambdasistemi/cardano-verifiable-encryption)
for the encryption of each vote to the ballot's key.
