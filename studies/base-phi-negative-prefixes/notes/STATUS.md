# Source and scope

F. Michel Dekking. INTEGERS 24 (2024), A24. [The Structure of Base Phi Expansions, unnumbered conjecture on p. 27, with Proposition 3 on p. 26](https://doi.org/10.5281/zenodo.10821672).

## Formal claim

Admissible words have no adjacent ones. Negative digits are padded with zeros beyond the finite expansion, as required to include 2, 3 and 4 for prefix 010. The two starting-index conventions are proved separately.

See `Phi.dekking`, `Phi.positive_dekking`, `Phi.scope`, `Phi.classification` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed Dekking’s examples and searched for Lucas gaps and negative prefixes. The trureturing dossier distinguishes its strict-depth proof from the two padded questions. No earlier solution of the padded versions was identified. The catalog had no matching study. The search cannot establish priority.

- [trureturing, Classify negative base-phi prefix occurrence sequences, release 8f61e708e239](https://www.trureturing.org/research/base-phi-negative-prefix-trident/) The existing Lean result imposes a last-nonzero-digit depth condition that excludes some padded occurrences.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
