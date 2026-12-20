# Projected stochastic domination for intersection products

**Verdict.** The finite comparison and the entropy replacement theorem are proved in Lean. This study applies the classical four functions theorem to a question about families closed under intersection. It does not resolve Frankl's conjecture.

Let $F,G$ be nonempty finite intersection-closed families on a finite ground set, $D=\{x\cap y:x\in F,\ y\in G\}$ and $P,Q$ their uniform input laws. Write $R\preceq P$ if every increasing function has expectation under $R$ at most its expectation under $P$. A subscript $A$ denotes restriction of rows to the coordinates in $A$, preserving multiplicities.

Choose $A$ to meet every set $z\setminus x$ with $z\in D$, $x\in F$ and $z\cup x\notin F$. Choose $B$ by the same rule for $G$. The two sets may overlap. Both choices may depend on the partner family.

* If a probability law $R$ on $D$ has decreasing mass along inclusion, then $R\preceq P$ if and only if $R_A\preceq P_A$. The analogous statement holds for $Q$.
* For **any** law $R$ on $D$ satisfying the two projected comparisons, there is a law $S$ on $D$ satisfying both full comparisons with $H(S)\ge H(R)$. One can take $S$ to be a full entropy maximizer. Every projected entropy maximizer is already a full maximizer.

**Least hitting set.** If the input columns are pairwise distinct, the unique least choice satisfying the hitting condition consists of the points $i$ with a witness $z\setminus x=\{i\}$ and $z\cup x\notin F$. With repeated columns it suffices to inspect differences internal to a class of identical columns. This describes the stated combinatorial condition. It does not assert minimality among all projections preserving the entropy optimum.

For $F=\{b,bc,abc\}$ and $G=\{a,ac,abc\}$ one can take $A=\{a\}$ and $B=\{b\}$. The support for the optimization is still the seven distinct intersection rows. The two constraints on their probabilities reduce to $\Pr(a)\le 1/3$ and $\Pr(b)\le 1/3$. See the [technical note](writeup/main.md) for the proof and edge cases.

## Lean map

All study declarations are in namespace `MeetProjection`. The input weights in Lean are arbitrary nonnegative constants per family, so the normalized case uses reciprocals of the family sizes. Entropy uses natural logarithms.

| Module | Main declarations | Result |
| --- | --- | --- |
| [Base](lean/Base.lean) | `admissible_iff_hits`, `stable_meetFamily` | Set conditions and stability of the intersection product |
| [Differences](lean/Differences.lean) | `test_twins`, `hits_iff_singletons` | Reduction to identical columns and the least hitting set for separating families |
| [Holley](lean/Holley.lean) | `holley_test` | Comparison allowing zero weights via Mathlib's four functions theorem |
| [Transport](lean/Transport.lean) | `lift_test` | Lifting a comparison through finite ordered labels |
| [Smooth](lean/Smooth.lean) | `optimum_falls` | A decreasing mass condition for entropy maximizers |
| [Main](lean/Main.lean) | `projected_iff`, `meet_projected_iff`, `of_free_additions`, `example_hits` | Projection criterion and concrete hitting sets |
| [Main](lean/Main.lean) | `meet_entropy`, `compact_projected`, `meet_replacement` | Projected maximizers, compactness and replacement of any projected feasible law |

## Source and verification

The comparison on fibers uses [Ahlswede and Daykin, Theorem 1, p. 183](https://link.springer.com/content/pdf/10.1007/BF00536201.pdf#page=1). The [classical Holley comparison](https://math.bme.hu/~balint/oktatas/perkolacio/percolation_papers/holley.pdf#page=2) motivates the product condition. This is an AI-assisted formal application submitted for review. The search for prior work was limited by database availability and no claim of priority is made.

Run from the repository root with the pinned Lean and Mathlib.

```sh
python -B tools/verify_study.py studies/meet-projection-order
python -B tools/validate_repo.py --strict-clean
```

[Audit.lean](lean/Audit.lean) prints the definitions, checks the principal statements and reports axioms for all study theorems.
