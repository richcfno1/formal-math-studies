# Commutator images with pinned diagonal pairs and repeated end blocks

**Resolved for finite posets and finite-dimensional block operators over any field.** Fix two diagonal functions $a,b$ on a finite poset. Which choices allow $AB-BA$ to equal every strictly supported incidence matrix? Exactly those for which $(a_i,b_i)$ differs at every comparable pair of distinct vertices. For a field with $q$ elements, a universal choice exists precisely up to height $q^2$. Every target then has $q^e$ lifts with that choice, for $e$ strict comparable pairs.

A repeated pair of scalar diagonal values at the two ends rules out universality. This study gives a complete image test in that setting when the middle operators are prescribed. It handles end blocks of arbitrary size and singular middle operators. It also computes the orbits of the intermediate factors, every feasible pair of factor ranks, the closest admissible change to the far corner, and the image of a sum of separately constrained commutators.

For example, one pinned middle coordinate and a pure corner of rank $n$ require exactly the positive numbers $m$ of summands satisfying $n+2\le 2m$ in the family `width_family`. Thus the minimum can grow without bound even though all middle operators are fixed scalars.

[Mathematical exposition](writeup/main.md) · [Lean entry point](lean/Main.lean)

### Origin and limitations

Gargate and de Mello's [Theorem 4.3, preprint p. 8](https://arxiv.org/pdf/2106.12726v1#page=8), [Israel Journal of Mathematics 252 (2022)](https://doi.org/10.1007/s11856-022-2350-2), describes images of multilinear polynomials when the upper triangular inputs vary freely over an infinite field. The constraints and inverse questions here are posed in this study. The proofs include finite fields and characteristic two.

The repeated-end theorem uses three block positions, with both exterior diagonal blocks normalized to zero by subtracting common scalar shifts. Full rectangular off-diagonal blocks may vary. The factors classify the borders after forgetting two arbitrary corner blocks that cancel from the commutator. For a general finite poset the theorem tests universal surjectivity. An arbitrary individual target under an arbitrary pattern of internal diagonal repetitions remains outside that conclusion.

Novelty is **unverified**. A literature and repository search through 2026-12-27 found no matching resolution, with uneven database access. This AI-assisted formal study has no peer-review claim.

### Lean map

The namespace is `Pinned`. All 136 named proof declarations in 20 proof modules are audited.

| Modules | Theorems | Role |
| --- | --- | --- |
| `Incidence`, `Collision` | `strict_comm`, `lift_last`, `collision`, `onto_separate` | A single forbidden target when a comparable pair repeats |
| `Recursion`, `FreeEntries`, `Palette` | `onto_iff`, `free_bijection`, `solution_count`, `palette`, `field_threshold` | Triangular synthesis, uniqueness and finite-field thresholds |
| `Cuts`, `Surgery`, `Bridge` | `rank_bump`, `exact_left`, `exact_right`, `pinned_profile` | Constrained products with both pins of full rank |
| `Spectrum`, `Gauge` | `rank_spectrum`, `factor_equivalence`, `gauge_iff` | Factor ranks and changes of intermediate basis |
| `Singular`, `Intervals`, `Complete` | `singular_profile`, `full_spectrum`, `minimum_ranks`, `product_test` | Arbitrary pins and exact solvability |
| `Blocks`, `Border` | `block_product`, `commutator_image`, `commutator_spectrum`, `commutator_orbits`, `same_orbit` | Actual commutators and their border factors |
| `Resize`, `RepairCorner` | `resize`, `attainable_rank`, `repair_test` | Nearest admissible corner at any target rank |
| `Waring`, `Ends` | `many_test`, `repeated`, `pure_width`, `width_family` | Sums, singular examples and exact thresholds |
| `Main` | `exterior_image`, `pure_obstruction` | A variable incidence middle with common end blocks |

The independent binary test enumerates 341 prescribed diagonal pairs and 19,065 indexed border targets with all attainable rank pairs for five choices of middle operators.

## Reproduction

Set `MATHLIB_DIR` to a built checkout at the revision in [metadata](metadata.json). From the repository root, use Lean 4.37.1 and run

```sh
python -B studies/triangular-commutator-resonance/scripts/check.py
python -B tools/verify_study.py studies/triangular-commutator-resonance
python -B tools/validate_repo.py --strict-clean
```

[Kernel replay](verification/verification.txt) · [Audit output](verification/audit.txt) · [Independent replay record](verification/nanoda.json) · [Checksums](verification/SHA256SUMS.txt)

The optional [independent replay](scripts/independent.py) needs `leanexport` and `nanoda_bin` on `PATH`. Its input is the compiled study. For example, in a POSIX shell with an absolute `MATHLIB_DIR`,

```sh
study="$PWD/studies/triangular-commutator-resonance"
python -B tools/verify_study.py "$study" --keep-build
libpath=$(cd "$MATHLIB_DIR" && lake env python -B -c 'import os; print(os.pathsep.join(map(os.path.abspath,os.environ["LEAN_PATH"].split(os.pathsep))))')
LEAN_PATH="$study/.build:$libpath" python -B "$study/scripts/independent.py"
```

Keep the resulting temporary `.build` directory out of version control and remove it before strict validation. The independent checker reads all targets listed in [Audit.lean](lean/Audit.lean). The finite experiments supply no proof certificates.
