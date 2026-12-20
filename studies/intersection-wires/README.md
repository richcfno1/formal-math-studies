# Two independent wires from a three-point intersection table

**Verdict.** Lean proves the complete region of positive integer pairs obtainable by local integer matrices for the table below and its tensor square.

Take the two chains $F=(b,bc,abc)$ and $G=(a,ac,abc)$ on three points. An input pair produces its intersection. Each site has a basis indexed by its possible values. The target shares a label of size $p$ between the first input and the output, and an independent label of size $q$ between the second input and the output. All maps act at single sites. A site may act jointly on its two copies.

| Copies | Maximal pairs, including their transposes | Maximum product |
| --- | --- | --- |
| One | $(2,3),(3,2)$ | 6 |
| Two | $(4,9),(5,8),(6,7),(7,6),(8,5),(9,4)$ | 42 |

Every positive pair dominated coordinatewise by a listed pair is attainable. All others are excluded. The optimum for two copies exceeds $6^2$. In the edge basis, achieving $(6,7)$ forces at least one first-input basis vector to have an image with two or more nonzero entries, even if the other maps are arbitrary integer matrices.

## Scope and sources

This is a worked formal application of the tensor spanning problem of [Brakensiek, Dhar, Gao, Gopi and Larson, pp. 2–3 and Theorem 1.1(3)](https://arxiv.org/pdf/2405.00778#page=2). Their result and [Kalai, Nevo and Novik, Lemma 3.7(1)](https://arxiv.org/pdf/1312.0209#page=9) imply characteristic-zero feasibility for the key pattern. The [technical note](writeup/main.md) explains that implication and the direct integral construction. The paper does not pose these two chains as a conjecture. The study makes no claim to priority. Some bibliographic databases restricted access. This is an AI-assisted technical contribution submitted for review.

[Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L591-L617) supplies the shared-label interpretation. [Mira's random-family inequality, equation (2)](https://github.com/Mira-Cult/math/blob/ea28013bc7ee4da8fdaa9318aefcbfe46fc46450/notes/combinatorics/union-closed-families/manuscripts/random-families.md#L24-L30) motivates the threshold comparison. The formal result concerns this finite example over the integers. It leaves Frankl's conjecture, general random-family inequalities, planar spectral values and arithmetic stability open here.

## Lean map

All names below are in namespace `Wire`.

| Module | Main statements | Role |
| --- | --- | --- |
| [Table](lean/Table.lean) | `output_op`, `op_to_edges`, `edges_to_op` | Masks, true bitwise intersection and both changes of basis |
| [Transfer](lean/Transfer.lean) | `transfer`, `square_restriction`, `forward`, `backward` | Local restrictions, composition and the square |
| [Bound](lean/Bound.lean) | `wire_bound`, `wire_bound_right` | General rank bounds via each input's degrees |
| [Limit](lean/Limit.lean) | `positive_limit`, `positive_limit₂` | Convert degree bounds to numerical exclusions |
| [Project](lean/Project.lean) | `smaller`, `swap_once`, `swap_twice` | Projection and symmetry of the pattern |
| [Sparse](lean/Sparse.lean) | `sparse`, `wires23` | Explicit signed sums give the output matrix |
| [Map67](lean/Map67.lean), [Map85](lean/Map85.lean), [Map94](lean/Map94.lean) | `wires67`, `wires85`, `wires94` | Integer certificates checked in the kernel |
| [Mixing](lean/Mixing.lean) | `active`, `row_price`, `mixing_required` | Necessary mixing in edge coordinates |
| [Main](lean/Main.lean) | `one_iff`, `two_iff`, `one_max`, `two_max`, `gain` | Complete classification in the original coordinates and arithmetic comparisons |

## Reproduction

Use the repository's pinned Lean and Mathlib versions. Run from the repository root.

```sh
python -B tools/verify_study.py studies/intersection-wires
python -B tools/validate_repo.py --strict-clean
```

[Audit.lean](lean/Audit.lean) prints the definitions, checks the principal statements and reports the axioms of every theorem. The certificate matrices live directly in the source. No external solver, search program or data file is part of the proof.
