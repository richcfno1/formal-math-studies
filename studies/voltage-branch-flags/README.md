# Component trajectories and branch prescriptions in elementary abelian voltage covers

**Verdict — resolved for the constrained questions posed here.** ChatGPT developed the Lean 4 code, independent finite tests and [technical notes](writeup/main.md). These are Apache-2.0 research materials without peer review. Priority is unverified.

Fix an ordered bouquet of loops. Each loop translates a sheet of an elementary abelian cover by a vector. Suppose that an observer knows the vector only modulo a specified subgroup. How many assignments give a prescribed number of components after **each** loop is exposed? Can the assignments also close the branch relation of a marked orientable surface, with every specified puncture actually ramified?

When the uncertainty subgroups increase by inclusion, one can count by ranks, intersections and a recursion removing the last puncture. Even a single prescribed loop inserted midstream can invalidate prediction from the current component count. A flag of future prescribed voltages restores an exact product formula. A separate cut criterion characterizes all possible terminal component subgroups for unrestricted handle slots.

## Setting and exact scope

The starting point is Jin Ho Kwak, Jaeun Lee and Alexander Mednykh, [*Enumerating branched surface coverings from unbranched ones*](https://doi.org/10.1112/S1461157000000395), LMS Journal of Computation and Mathematics 6 (2003), §2, (C1)–(C3), Theorem 1 and Corollary 1. Their classification motivates this self-posed inverse problem. For the orientable presentation with abelian deck group the conditions are generation, zero total puncture voltage and nonzero individual puncture voltages.

* **Affine trajectories.** For the ordered nonfixed slots the uncertainty subspaces are nested. The centres are arbitrary. Zero can be excluded separately at each slot. Exact fixed voltages may be interleaved without a nesting condition on them. This product formula asks for the full sequence of ranks augmented by a flag of remaining prescribed voltages.
* **Surface closure.** Handles and branch slots together are ordered by inclusion of uncertainty subspaces. Here the input gives ordinary prefix ranks. The product with branch correction counts marked assignments on the fixed bouquet. Its positivity is equivalent to existence. The more general piece formula allows several total constraints, each target in the initial subgroup.
* **Exact reachability.** A different theorem for unpunctured affine sets gives every possible terminal rank and tests equality with an arbitrary target subgroup. The subspace calculation works over finite fields. The interpretation by ordinary walks and sheet counts uses the prime field.
* **Markings.** For connected bouquets, fibre conjugacy is equivalent to a linear change of deck coordinates. Division by a subgroup order requires a stable collection. The main formula does not divide by a relabelling group. Continuous surface realization and the classification of topological coverings are background results, outside the Lean claims.

## Lean map

All declarations use `Ramification`. The [audit](lean/Audit.lean) prints the definitions, checks the advertised statement types and requests axiom reports for all 125 lemmas and theorems.

| Modules | Mathematical content |
| --- | --- |
| [Voltages](lean/Voltages.lean), [Lifts](lean/Lifts.lean) | `walk_iff`, `component_index`, `component_count` and `face_returns` identify the reachable cosets and return orbits. |
| [Bands](lean/Bands.lean), [Windows](lean/Windows.lean) | `capacity_eq` counts affine slices with an optional deletion. `tally_count` computes a prescribed pattern of nested events. |
| [Flags](lean/Flags.lean), [Transition](lean/Transition.lean), [Atlas](lean/Atlas.lean) | `watch_chain`, `weight_count`, `transfer` and `trajectory_count` give an exact product including fixed voltages. |
| [OneLoop](lean/OneLoop.lean), [Routes](lean/Routes.lean), [Spectrum](lean/Spectrum.lean), [Targets](lean/Targets.lean) | `one_loop`, `spectrum_exact`, `full_criterion` and `target_criterion` give the sharp interval and cut theorems. `compatible` ignores the puncture bit throughout this group. |
| [Registry](lean/Registry.lean), [Snoc](lean/Snoc.lean) | `lists_step`, `lists_end`, `sum_poles` and `align_after` carry ordinary ranks and affine data across a block. |
| [Capping](lean/Capping.lean), [Charge](lean/Charge.lean) | `closing_image`, `closing_card` and `charged_count` prove the correction for a prescribed sum. |
| [Pieces](lean/Pieces.lean), [Connectivity](lean/Connectivity.lean) | `factorization`, `component_profile` and `transitive_count` count concatenated pieces and connected assignments. |
| [Surface](lean/Surface.lean), [Euler](lean/Euler.lean) | `surface_mem`, `surface_formula` and `branched_euler` connect the count to the orientable bouquet presentation and combinatorial Euler characteristic. |
| [Rigidity](lean/Rigidity.lean), [Unmark](lean/Unmark.lean) | `fibre_rigidity`, `map_determined` and `unmarked_count` control sheet relabellings. |
| [Main](lean/Main.lean) | `fixed_obstruction`, `first_branch_obstruction` and `cover_exists` give two obstructions and the surface existence test. |

## Evidence and boundaries

The [finite experiments](scripts/check.py) compared the flag counts with 100,736 binary words across 2,048 instances. They also tested 5,880 prescribed puncture pairs, 64 genus-one cases with 4,608 closed words (3,072 connected), and 8,192 exact subgroup queries. Over a ternary deck of order nine the script checked Euler counts and relabelling classes for 480 connected sphere presentations. Empty words have one realization, a single genuinely ramified puncture cannot close, and a repeated subspace in a flag forces consistent records.

The search on 2026-12-27 included the catalog, concurrent worktrees, the source and its citations, voltage cover enumeration, and finite-field rank counting. Ferrers support matrices already account for a homogeneous special case. The [metadata](metadata.json) lists prior art and access limits. The search did not establish priority. Lean checks the stated combinatorial objects and leaves alignment with the source open to independent review. See the [audit guidance](../../AI-CONTRIBUTING.md).

## Reproduction

Set `MATHLIB_DIR` to a built checkout at the revision in [metadata](metadata.json). From the repository root, use Lean 4.37.1 and run

```sh
python -B studies/voltage-branch-flags/scripts/check.py
python -B tools/verify_study.py studies/voltage-branch-flags
python -B tools/validate_repo.py --strict-clean
```

[Kernel replay](verification/verification.txt) · [Audit output](verification/audit.txt) · [Independent replay record](verification/nanoda.json) · [Checksums](verification/SHA256SUMS.txt)

The optional [independent replay](scripts/independent.py) needs `leanexport` and `nanoda_bin` on `PATH`. Its input is the compiled study. For example, in a POSIX shell with an absolute `MATHLIB_DIR`,

```sh
study="$PWD/studies/voltage-branch-flags"
python -B tools/verify_study.py "$study" --keep-build
libpath=$(cd "$MATHLIB_DIR" && lake env python -B -c 'import os; print(os.pathsep.join(map(os.path.abspath,os.environ["LEAN_PATH"].split(os.pathsep))))')
LEAN_PATH="$study/.build:$libpath" python -B "$study/scripts/independent.py"
```

Keep the resulting temporary `.build` directory out of version control and remove it before strict validation. The independent checker reads all targets listed in [Audit.lean](lean/Audit.lean). The finite experiments supply no proof certificates.
