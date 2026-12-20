# Counting canyon polycubes with and without a rectangular base

The two printed geometric rules admit enough planar polycubes to contradict the proposed leading asymptotic. For solid columns on a full rectangular base the proof gives a three-term expansion with an exact third coefficient.

The lower bound of 3·2^(v−1)−6 applies to the printed rules and also to solid columns alone. A full rectangular base is an additional condition suggested by the sequence cited in the source. Author intent is unconfirmed.

## Problem and status

C. Carré, N. Debroux, M. Deneufchâtel, J.-Ph. Dubernard, C. Hillairet, J.-G. Luque, O. Mallet. Journal of Integer Sequences 18 (2015), Article 15.11.4. [Conjecture 13, p. 19](https://cs.uwaterloo.ca/journals/JIS/VOL18/Dubernard/dub4.pdf#page=19).

**Disproved-with-nuance** · `unverified-novel`. Checked the study’s comparison with OEIS A239257 and searched for canyon polycubes and the proposed enumeration. No earlier resolution of either model was found. Agreement with reported small counts alone cannot determine an intended geometric definition. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Canyon.conjecture13`, `Canyon.literal_refutation`, `Canyon.corrected`, `Canyon.exact_count`.

- [`Cells.lean`](lean/Cells.lean) Expresses translation normalization, connectivity and the stated geometric rules.
- [`Solid.lean`](lean/Solid.lean) Counts solid shapes with full base via row and column profiles.
- [`Journal.lean`](lean/Journal.lean) Proves the literal refutation and the three-term estimate under the additional base condition.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/canyon-polycube-asymptotics
```

The verifier treats Lean warnings as errors and replays all 18 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
