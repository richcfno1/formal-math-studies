# When graph Bell numbers fail nearest-integer approximation

The complement of the third power of a path refutes the proposed eventual geometric rounding law. On every nine consecutive indices, any real geometric sequence misses at least one graph Bell number by more than one half.

The count uses partitions into independent sets. The inequality excludes any tie convention for nearest integers, even with a new parameter pair for each window. Only k = 3 is needed to refute the universal statement.

## Problem and status

B. Duncan, R. Peele. Journal of Integer Sequences 12 (2009), Article 09.7.1. [Definition 4.1, p. 9, and Conjecture 4.1, p. 10](https://cs.uwaterloo.ca/journals/JIS/VOL12/Peele/peele5.pdf#page=10).

**Disproved** · `unverified-novel`. Reviewed OEIS A276720 and indexed ProbXiv discussion of a recurrence-based interpretation. Searching for Duncan, Peele and quasigeometric graph Bell numbers yielded no prior disproof of nearest-integer rounding. The full ProbXiv page was inaccessible during this review. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [OEIS A276720, partitions with blocks spanning at most four consecutive positions](https://oeis.org/A276720) The generating function and recurrence are known. This formalization derives the recurrence from the graph definition before analyzing the rounding error.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `GraphBell.duncanPeele`, `GraphBell.kThree`, `GraphBell.everyNine`, `GraphBell.resolution`, `GraphBell.recurrence`.

- [`Base.lean`](lean/Base.lean) Identifies the path-power complement and counts its stable partitions.
- [`Recurrence.lean`](lean/Recurrence.lean) Derives the recurrence from the finite-state partition count.
- [`Window.lean`](lean/Window.lean) Extracts an exponential lower bound on the worst error in a nine-term window.
- [`Journal.lean`](lean/Journal.lean) Combines the initial windows with the uniform estimate to refute eventual rounding.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/graph-bell-rounding
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
