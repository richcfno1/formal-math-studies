# A sharp bound for outer-independent double Roman domination

Every connected graph of order n ≥ 3 and size m satisfies 4γ ≤ 5n + 2(m − n + 1). This implies the cactus bound, with exactly two exceptions if the conjecture includes all orders.

The literal connected cactus formulation fails for K₁ and K₂ alone. For each positive cycle count k the study constructs a connected cactus with 6k vertices and domination weight 8k attaining equality. There is no classification of all equality graphs.

## Problem and status

S. Nazari-Moghaddam, M. Chellali, S. M. Sheikholeslami. Ars Combinatoria 162 (2025), 51–70. [Outer Independent Double Roman Domination in Unicyclic and Bicyclic Graphs, Conjecture 3.3 on p. 70](https://combinatorialpress.com/article/ars/Volume%20162/outer-independent-double-roman-domination-in-unicyclic-and-bicyclic-graphs.pdf#page=20). [DOI 10.61091/ars162-05](https://doi.org/10.61091/ars162-05).

**Nuanced** · `unverified-novel`. Checked the cactus definition and the order hypothesis in the earlier tree bound against the conjecture. Searches for outer-independent double Roman domination and cactus bounds found no previous general solution among the records consulted. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Exact.lean) is the starting point for the formalization. The main results are `Roman.cactusResult`, `Roman.literal`, `Roman.classification`, `Roman.allConnected`, `Roman.allCycles`, `Roman.Family.sharp`.

- [`Definition.lean`](lean/Definition.lean) Defines the four labels, the minimum weight, undirected simple cycles and cacti.
- [`Cover.lean`](lean/Cover.lean) Proves the weighted vertex-cover estimate used in the labeling construction.
- [`Spanning.lean`](lean/Spanning.lean) Derives the connected-graph bound and compares cycle rank to the count of simple cycles.
- [`Exact.lean`](lean/Exact.lean) Separates the two small exceptions from the complete positive result.
- [`Answer.lean`](lean/Answer.lean) Verifies the family attaining the bound.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/outer-independent-double-roman-bound
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
