# Limit repetitions of shortest period in Dejean words

For every k ≥ 5 there is an infinite Dejean word whose factors attaining exponent k/(k−1) all have least period k−1. Every window of length k+2 contains such a factor.

The factors are contiguous and nonempty. Equality forces least period k−1, and the window statement rules out vacuous equality avoidance. The minimum number of distinct limit repetitions is a separate question.

## Problem and status

G. Badkobeh, M. Crochemore, M. Rao. RAIRO – Theoretical Informatics and Applications 48 (2014), 419–430. [Conjecture 5.4, p. 429](https://www.numdam.org/item/ITA_2014__48_4_419_0.pdf#page=11). [DOI 10.1051/ita/2014017](https://doi.org/10.1051/ita/2014017).

**Proved** · `unverified-novel`. Checked the source, Rao’s 2017 habilitation (Conjecture 4.20), and follow-up work on finite repetition thresholds and limit repetitions. The original article includes a five-letter construction. No general solution was located in the records reviewed. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Limit.lean) is the starting point for the formalization. The main results are `LimitWords.conjecture_5_4`, `LimitWords.explicit_result`.

- [`Limit/Definition.lean`](lean/Limit/Definition.lean) Translates the least-period bound and its equality case into constraints on matches.
- [`Limit/Uniform.lean`](lean/Limit/Uniform.lean) Assembles the finite block certificates for the smaller alphabets.
- [`Limit/GridUpper.lean`](lean/Limit/GridUpper.lean) Establishes the bound for the row construction.
- [`Limit/Compact.lean`](lean/Limit/Compact.lean) Passes from unbounded finite lengths to an infinite word.
- [`Limit.lean`](lean/Limit.lean) Combines the two ranges and derives both local window properties.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. From the repository root run

```sh
python tools/verify_study.py studies/shortest-limit-repetitions
```

The verifier treats Lean warnings as errors and replays all 46 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

To compare the 22 substitution certificates with the Lean sources and the table in the note, run `python -B scripts/generate_uniform.py --check --appendix` from this directory.
