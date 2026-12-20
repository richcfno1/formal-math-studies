# Greedy termination and a linear bound for squarefree extensions

A ternary squarefree seed of length 245m+98 can have at least m distinct internal extensions while the nonchalant algorithm stops after exactly m insertions. Prefixes of the same construction give a linear lower bound for every sufficiently large length.

The rightmost legal gap is chosen first, then the least successful letter. All gaps count for termination and only interior gaps count for the extension bound. The construction disproves Conjecture 11 and proves Conjecture 10.

## Problem and status

J. Grytczuk, H. Kordulewski, B. Pawlik. Journal of Integer Sequences 24 (2021), Article 21.8.7. [Conjecture 11, p. 9, and the related Conjecture 10, p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=9).

**Nuanced** · `unverified-novel`. Searched for nonchalant squarefree extension, the authors and both conjecture numbers. Reviewed the recorded journal and preprint comparison and the search for previous finite-run counterexamples. No earlier resolution surfaced. The earlier ProbXiv screen was limited to indexed results. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Nonchalant.lean) is the starting point for the formalization. The main results are `Nonchalant.refute11`, `Nonchalant.stopping_family`, `Nonchalant.prove10`, `Nonchalant.all_lengths`.

- [`Rules.lean`](lean/Rules.lean) Defines insertion and the rightmost-gap greedy rule.
- [`Run.lean`](lean/Run.lean) Follows the finite insertion trajectory to a blocked word.
- [`Sites.lean`](lean/Sites.lean) Counts distinct internal extensions of seeds and prefixes.
- [`Nonchalant.lean`](lean/Nonchalant.lean) Combines the finite-run family and the all-length lower bound to settle both assertions.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. From the repository root run

```sh
python tools/verify_study.py studies/nonchalant-squarefree-termination
```

The verifier treats Lean warnings as errors and replays all 17 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
