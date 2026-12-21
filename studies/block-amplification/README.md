# Quadratic amplification for the union-closed sets conjecture

**Verdict.** Lean proves an equivalence and a conditional construction. Frankl's conjecture remains open in this study.

Suppose a finite union-closed family of $f\ge 2$ distinct sets on $v$ points has every point in strictly fewer than half its sets. Put $r=4f$, $w=8(r+5)$ and $C=8(1+rwv)$. For **every** integer $n\ge1$ there is a union-closed family with at least $2^{n^2}$ sets on a ground partitioned into at most $Cn$ blocks, each met by strictly fewer than half the sets. The number of points inside one block is unrestricted.

Consequently Frankl's conjecture is equivalent to the uniform estimate $\log_2 M=o(k^2)$ for families of size $M\ge2$ satisfying this strict condition with at most $k$ blocks. It even suffices to have the required bound at arbitrarily large budgets for each target coefficient. An equivalent test uses the number of distinct inclusion-maximal incidence columns. The proof specifies no starting counterexample.

## Background

[Bruhn and Schaudt, Section 1, page 1](https://arxiv.org/pdf/1309.3297#page=1) give the parent conjecture. We use the form with at least two distinct sets. A family with only one nonempty set already satisfies the conclusion.

[Long's block rank bound, equation (2) and Section 3](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/union-products/support-rank.md) gives $\log_2 M\le k(k+1)$ even when the block condition allows equality. The converse question about improving the order for the strict condition is posed here. The use of products and suppression of mixed unions is related to [Long's two-family equivalence](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/union-products/equivalence.md). The [proof guide](writeup/main.md) explains how the code and the two kinds of blocks interact.

## Lean map

| Modules | Main claims |
| --- | --- |
| `CodeRaw`, `Code` | `code_raw`, `codes` construct the balanced array and delete a matching |
| `HeavyDefs`, `Heavy`, `Multiplicity` | `heavy_join`, `heavy_card`, `singles_bound` control the free data at a position |
| `Light`, `LightCode`, `LightBound` | `light_count`, `switch_union`, `light_bound` quantify the loss of choices and the point frequencies |
| `Layers`, `Budget`, `Products` | `pool_lower`, `pool_rare`, `layer_budget` bound all mixed layers together |
| `Encode`, `Amplification`, `Scale` | `encode`, `finite_lift`, `amplify` produce ordinary finite families at each scale |
| `Columns` | `large_iff_many` transfers the same budgets and size thresholds to distinct maximal columns |
| `Main` | `quadratic_growth`, `frankl_iff_subquadratic`, `frankl_iff_sparse_scales`, `frankl_iff_one_scale`, `frankl_iff_column_test` and two boundary checks |

All names are in namespace `Amplify`. The integers in `Below` avoid logarithms and division. The proof uses strict inequalities throughout the frequency test. Allowing equality in that test changes the question. No priority claim is made. The literature search had incomplete index coverage and the argument has not been peer reviewed.

## Reproduction

Run from the repository root with the pinned Lean and Mathlib versions.

```sh
python -B tools/verify_study.py studies/block-amplification
python -B tools/validate_repo.py --strict-clean
```

The proof has no external data dependencies. See [Audit.lean](lean/Audit.lean) for definitions, theorem statements and axiom checks.
