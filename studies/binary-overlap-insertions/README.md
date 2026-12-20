# Uniform termination of greedy overlap-free binary insertions

The standard nonchalant construction stops after eleven insertions at length twelve. Even when the insertion gap is arbitrary, the endpoint preference rule permits at most 92 moves from an overlap-free seed.

The published priority minimizes suffix length before choosing the smaller letter. The wider rule requires choosing zero at either endpoint if both letters work there. Initial lengths of at least 28 give an upper bound of 64 moves.

## Problem and status

J. Grytczuk, H. Kordulewski, B. Pawlik. Journal of Integer Sequences 24 (2021), Article 21.8.7. [Squarefree Extensions of Words, Question 14 on p. 11 and the recursion in §2.1 on p. 3](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=11).

**Disproved** · `unverified-novel`. Checked the archived prior-art record and searched for nonchalant binary overlap-free extensions and Question 14. Extremality of the terminal word was known. No earlier general bound for this insertion rule was found. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [L. Mol, N. Rampersad and J. Shallit, Extremal overlap-free and extremal β-free binary words, EJC 27 (2020), P4.42](https://doi.org/10.37236/9703) Prior extremality of the terminal word. The contribution here includes the general termination bound.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Question.lean) is the starting point for the formalization. The main results are `Overlap.exact_standard`, `Overlap.question14_negative`, `Overlap.steps_le`, `Overlap.large_steps_le`.

- [`Question.lean`](lean/Question.lean) Verifies the exact trajectory from zero and its terminal word.
- [`Potential.lean`](lean/Potential.lean) Uses a decreasing rank to bound arbitrary runs satisfying the endpoint rule.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/binary-overlap-insertions
```

The verifier treats Lean warnings as errors and replays all 11 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
