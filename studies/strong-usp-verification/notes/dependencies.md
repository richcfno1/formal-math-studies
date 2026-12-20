# Local Lean dependencies

The complexity statements use CSlib's multitape machine definitions, its polynomial-time certificate machinery and the proved NP-completeness of [three-dimensional matching](../lean/CslibFrontier/Computability/Complexity/Problems/ThreeDimensionalMatching.lean). These files are existing work by the authors named in their headers. The new proof is in [USP](../lean/USP/) and [Main.lean](../lean/Main.lean).

For a self-contained build, the study includes precisely the source files in the transitive CSlib import graph of `USP.Fixed`. All module paths and copyright headers are preserved. The two upstream revisions use the [Apache License 2.0](../../../LICENSE). See also the [upstream CSlib Frontier notice](CSlibFrontier-NOTICE.txt), reproduced in full for provenance. Only a subset of the files covered by that notice occurs here.

| Local subtree | Pinned upstream | Modules |
| --- | --- | ---: |
| [Cslib](../lean/Cslib/) | [leanprover/cslib at 563b555](https://github.com/leanprover/cslib/tree/563b555c8d96cd552e9943adf7bf560801c12603/Cslib) | 37 |
| [CslibFrontier](../lean/CslibFrontier/) | [cslib-community/cslib-frontier at 722de79](https://github.com/cslib-community/cslib-frontier/tree/722de7971fc0399b10b6e2e3da0d8f2591144197/CslibFrontier) | 432 |

## Local adaptations

Upstream pins Lean 4.37.0. The study compiles these sources with the repository's Lean 4.37.1 and pinned Mathlib. CSlib Frontier compiles with `autoImplicit=false`, matching the upstream setting. Every module compiles with warnings treated as errors.

Five files use explicit phase annotations on Aesop rules with percentage priorities. The local versions let Aesop infer the phase from the same percentages. This avoids a keyword that the repository's source scanner rejects. Aesop's [rule parser at the pinned revision](https://github.com/leanprover-community/aesop/blob/ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2/Aesop/Frontend/RuleExpr.lean#L542-L543) assigns these rules the identical search phase. The percentages, tactic bodies and mathematical statements are unchanged. Each adapted source has an introductory comment.

- [Probability/PMF/Finiteness.lean](../lean/CslibFrontier/Probability/PMF/Finiteness.lean)
- [Tactic/ENNRealToReal.lean](../lean/CslibFrontier/Tactic/ENNRealToReal.lean)
- [Tactic/PolyTime.lean](../lean/CslibFrontier/Tactic/PolyTime.lean)
- [Tactic/PolyTime/ControlFlow.lean](../lean/CslibFrontier/Tactic/PolyTime/ControlFlow.lean)
- [Tactic/PolyTime/Simp.lean](../lean/CslibFrontier/Tactic/PolyTime/Simp.lean)

The local [list homomorphism file](../lean/Cslib/Foundations/Control/Monad/IsMonadHom/List.lean) retains just `map_listFoldlM`, the one lemma used by [CoinTape](../lean/CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/CoinTape.lean). Its statement and proof are unchanged. The omitted lemmas required the private implementation of Lean's list operations. The retained lemma uses a regular import of `Init.Data.List.Control`, which also makes the import root visible to the repository validator.

One trailing blank line was removed from [OfFn.lean](../lean/CslibFrontier/Foundations/Data/List/OfFn.lean).

No external CSlib checkout, binaries or network access are used by the study verifier. A built checkout of the repository's pinned Mathlib is required. All local sources are covered by [the SHA-256 manifest](../verification/SHA256SUMS.txt).
