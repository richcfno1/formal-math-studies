# Intersection products of two rooted forest ideal families

**Verdict.** Lean proves the double-sampling inequality for every finite mixture of the rooted forest models described here. The underlying estimate compares **two different forests**, with weights computed separately for each one. The unrestricted union-closed sets conjecture remains open in this study.

A root is a maximum. A row may contain a vertex only if it also contains all its descendants. Take all such rows, with uniform mass. The two forests may have different roots, components and ancestry relations on the same finite set of labels. Each may also have its own constant zero and constant one coordinates.

Write $p_F(i)$ for the fraction of rows of $F$ containing $i$. For two families set $F\wedge G=\{x\cap y:x\in F,\ y\in G\}$, counting each output once. The recursive nonnegative weights in [Model](lean/Model.lean) satisfy
$$
 \sum_i w_F(i)=\log |F|,\qquad
 \log |F\wedge G|\ \ge\ w_F\cdot p_G+w_G\cdot p_F .
$$
All logarithms in the formalization are natural. For independent draws $F,G$ from any finite list with probability weights, it follows that
$$
 \mathbb E\log |F\wedge G|\ \ge\
 2\left(\min_i\mathbb E p_F(i)\right)\mathbb E\log |F|.
$$
Lean uses any common lower bound on the mean frequencies and proves the homogeneous version for nonnegative list weights. No minimum over an empty ground set is needed.

The [technical note](writeup/main.md) gives the recursion and proof. For a three-point example, take the tree with root 2 and children 0, 1 and the tree with root 1 and children 0, 2. Each has five rows. Together they give seven distinct intersections. The last theorem of [Main](lean/Main.lean) checks these values and applies the bound.

## Lean map

The namespace is `ForestMeet`.

| Module | Main declarations | Purpose |
| --- | --- | --- |
| [Model](lean/Model.lean), [Bounds](lean/Bounds.lean) | `Model`, `Valid`, `scale_le` | Recursive construction with coordinate freshness and disjoint products |
| [Basics](lean/Basics.lean) | `card_rows`, `freq`, `meets` | Actual row counts, occurrence counts and intersection closure |
| [Scalar](lean/Scalar.lean) | `toll_mono`, `loss`, `pack` | Entropy increments, secant estimate and two-branch bound |
| [Weights](lean/Weights.lean) | `w_nonneg`, `sum_w` | Nonnegativity and normalization |
| [Restrict](lean/Restrict.lean), [Cost](lean/Cost.lean) | `select_row`, `retain` | Cost of conditioning a single component |
| [Outputs](lean/Outputs.lean), [Split](lean/Split.lean) | `out_add`, `splitting` | Disjoint outputs and a largest-component split |
| [Main](lean/Main.lean) | `forest_bound`, `forest_mixture`, `forks_example` | Pair inequality, finite mixtures and a concrete example |

## Source and scope

The target is a special case of [Mira-Cult, An equivalent question about two random families, equation (2)](https://github.com/Mira-Cult/math/blob/ea28013bc7ee4da8fdaa9318aefcbfe46fc46450/notes/combinatorics/union-closed-families/manuscripts/random-families.md#L24-L30), after row-wise complementation. [Hachimori and Kashiwabara, Theorem 2.9](https://arxiv.org/pdf/2511.19833#page=5) study the average size of an ideal in one rooted forest. Their theorem concerns a different statistic. The pairwise weight inequality is formulated here. The search for prior work was limited by database access and priority is unverified.

This is an AI-assisted formal study submitted for review. Lean uses an inductive definition of forest models. The translation from a conventional finite rooted forest to this recursion is explained in the note. The build has no external data certificates.

## Reproduce

Run from the repository root with the pinned Lean and Mathlib.

```sh
python -B tools/verify_study.py studies/forest-intersections
python -B tools/validate_repo.py --strict-clean
```

[Audit.lean](lean/Audit.lean) prints the model and proof predicates, checks the principal statements and lists the axioms of every study theorem.
