# Single-root tests for Frankl-completeness

**Proved for every fixed nonnegative point weight vector.** Consider an intersection-closed family on a finite set that contains the top row. In Poonen's weight criterion one would normally test every intersection-closed family stable under intersection with the original rows. It suffices to test a special type of family obtained from the full cube by deleting an upper family of rows missing one designated point. Each deleted row must force that point under closure. Conversely, all these tests are necessary.

Equivalently, the weight of each designated point times the size of **any** subfamily of its forcing event must be at most the weighted number of downward edges leaving that subfamily. This gives a minimum-cut formulation with one network per point. The networks can be exponential in the number of points.

## Question and limits

[Pulaj, Section 5, Questions 1 and 2](https://arxiv.org/pdf/1702.05947#page=17) discusses earlier proposals using one family per point. Those tests have counterexamples. We ask here whether allowing **every** upper subfamily of each event recovers the full criterion. [The proof guide](writeup/main.md) shows how two proper subfamilies detect the obstruction in Pulaj's Proposition 12.

Lean proves the equivalence of three finite systems of inequalities. It allows the zero vector, an empty ground set, and stable test families without the top or bottom row. For Frankl-completeness one needs a nonzero vector, which can then be normalized. The equivalence does not supply one for every family. The general union-closed sets conjecture remains open in this study.

## Lean guide

All names below are in the namespace `Trigger`.

| Files | What to check |
| --- | --- |
| `Model`, `RootDefs`, `Main` | Closure maps, `score`, `Tests`, `StableCheck`, `Cuts` |
| `SmoothBase`, `Smooth`, `Layer`, `Bound` | `smooth` controls all positive differences, `layer_bound` and `root_boundary` turn the tests into boundary bounds |
| `Cells`, `Fibre`, `Transport` | `density_sum`, `cell_increase`, `local_density`, `reserve_le` distribute each row over its generators and compare neighboring fibres |
| `Reindex`, `Main` | `pivot_swap`, `edge_estimate`, `weighted_rows` prove the signed bound with decreasing row weights |
| `Stable`, `Main` | `necessary`, `sufficient_from_decr` and `single_root_iff` give both directions for stable families |
| `Main` | `positive_diff`, `tests_iff_cuts`, `stable_iff_cuts` give the arbitrary-subfamily formulation |
| `Audit` | Definition bodies, signatures and axiom dependencies |

The interpretation via Poonen's theorem, the network algorithm, the spectral consequence and the numerical illustration are outside the Lean statements.

## Reproduction

From the repository root, run

```sh
python -B tools/verify_study.py studies/single-root-certificates
python -B tools/validate_repo.py --strict-clean
```

The verifier checks compilation, axiom use and kernel replay. A separate local Nanoda run for all 60 theorem targets checked 10,509 declarations. The proofs do not use enumeration or an optimization oracle.

This AI-assisted study has not been peer reviewed. The [literature search](metadata.json) through 2026-12-20 had limited access to some indexes. Priority of the characterization remains unverified.
