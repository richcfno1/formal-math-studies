# Source and scope

Mateusz Miotk. Discrete Mathematics Letters 16 (2025), 29–34. [On a Class of Graphs with Equal Domination and Certified Domination Numbers, Conjecture 4.1 on p. 34](https://www.dmlett.com/archive/v16/DML25_v16_pp29-34.pdf#page=6). [DOI 10.47443/dml.2025.085](https://doi.org/10.47443/dml.2025.085).

## Formal claim

For each positive k a tree of order 7k + 6 has a certification gap k. Uniqueness of its minimal DD₂ spanning forest addresses both existential and universal readings. The corrected characterization applies to trees of order at least two.

See `Certified.refuted`, `Certified.arbitrary_gap`, `Certified.exact_gap`, `Certified.unique_decomposition`, `Certified.necessary`, `Certified.corrected` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked Miotk's conjecture and searched for certified domination, DD₂ forests and structural decompositions. An earlier constructive characterization by Cabrera-Martínez is related. Its full text was unavailable in the source audit. No direct prior disproof of this decomposition criterion surfaced in the consulted material.

- [A. Cabrera-Martínez, constructive characterization of trees with equal domination and certified domination numbers](https://doi.org/10.1007/s13226-025-00907-1) Related characterization of the equality class. This study addresses Miotk's specific spanning-forest criterion and makes no claim to a first characterization.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
