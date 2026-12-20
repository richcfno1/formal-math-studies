# Intermediate Circular Repetition Thresholds

**Verdict**: `proved`  
**Primary Source**: James D. Currie, Lucas Mol, and Narad Rampersad, *The Electronic Journal of Combinatorics* 26(2) (2019), #P2.31, Section 1, p. 3 ([doi:10.37236/7985](https://doi.org/10.37236/7985), [arXiv:1803.08145](https://arxiv.org/abs/1803.08145)); restated as Conjecture 1 in Lucas Mol and Narad Rampersad, *RAIRO – Theoretical Informatics and Applications* 54 (2020), Article 6, p. 4 ([doi:10.1051/ita/2020006](https://doi.org/10.1051/ita/2020006), [arXiv:1912.11388](https://arxiv.org/abs/1912.11388))  
**AI Research Models**: `Gemini`, `ChatGPT`, `Claude`  
**License**: Apache-2.0 (open-source Lean formalization and informal technical notes; not a published paper).

---

## Summary

How small can the largest repetition exponent of a circular word on $n \ge 2$ letters be if **every sufficiently large length** must occur? This study determines the exact intermediate circular repetition threshold $\mathrm{CRT}_I(n)$ for every $n \ge 2$ in Lean 4, establishes sharp attainment at the endpoint, and derives the conjectured equality $\mathrm{CRT}_I(n) = \mathrm{CRT}_W(n) = \mathrm{RT}(n)$ for all $n \ge 4$ (and in fact all $n \ge 3$):

| Alphabet size $n$ | Intermediate circular $\mathrm{CRT}_I(n)$ | Weak circular $\mathrm{CRT}_W(n)$ | Linear $\mathrm{RT}(n)$ |
| --- | --- | --- | --- |
| $2$ | $7/3$ | $2$ | $2$ |
| $3$ | $7/4$ | $7/4$ | $7/4$ |
| $4$ | $7/5$ | $7/5$ | $7/5$ |
| $n \ge 5$ | $n/(n-1)$ | $n/(n-1)$ | $n/(n-1)$ |

Key verified facts:

- **All alphabets (`Repetition.all_alphabets`)**: Evaluates the Mathlib real infimum `CRTI n` over finite circular words (`List (Fin n)` closed under rotations, factors, and least positive periods) for every $n \ge 2$.
- **Sharp endpoint at all sufficiently large lengths (`Repetition.every_sufficiently_large_length`, `Repetition.sharp_endpoint`, `Repetition.strict_iff`)**: For each fixed $n \ge 2$, a single cutoff $N$ works for every circumference $L > N$ when equality at the endpoint is allowed, and the admissible strict bounds form the exact open interval $(\mathrm{CRT}_I(n), \infty)$.
- **Conjecture of Currie, Mol, and Rampersad (`Repetition.currie_mol_rampersad`, `Repetition.same_three`, `Repetition.other_thresholds`)**: Proves $\mathrm{CRT}_I(n) = \mathrm{CRT}_W(n) = \mathrm{RT}(n)$ for all $n \ge 4$ (and more generally $n \ge 3$), without assuming any external weak-threshold equality.
- **Binary exception (`Repetition.binary`)**: Proves $\mathrm{CRT}_I(2) = 7/3$ while $\mathrm{CRT}_W(2) = \mathrm{RT}(2) = 2$.

## Links

- Technical notes: [writeup/main.md](writeup/main.md)
- Primary Lean statements: [lean/Repetition.lean](lean/Repetition.lean)
- Axiom & definition audit: [lean/Audit.lean](lean/Audit.lean)
- Parallel DAG verifier: [scripts/verify.py](scripts/verify.py)
- Verification logs: [verification/verification.txt](verification/verification.txt) · [verification/audit.txt](verification/audit.txt) · [verification/SHA256SUMS.txt](verification/SHA256SUMS.txt)

## Formalized Modules & Key Theorems

The formalization comprises 168 self-contained Lean 4 library modules under [lean/](lean/) (`Circular.*`, `Intermediate.*`, `Repetition.*`, and `Repetition`) plus [lean/Audit.lean](lean/Audit.lean). All finite certificates are embedded directly as Lean source files; no external search program or binary data file is required.

| Module / Directory | Contents |
| --- | --- |
| [lean/Repetition/FiniteWords.lean](lean/Repetition/FiniteWords.lean) | Independent finite-list specification (`Word`, `Period`, `LeastPeriod`, `Factor`, `Conjugate`, `CircularFree`, `Linear`, `Weak`, `Intermediate`) and equivalence with periodic readings limited to one turn (`circle_length_iff`). |
| [lean/Repetition/Definitions.lean](lean/Repetition/Definitions.lean) | Real infimum definitions `RT`, `CRTW`, and `CRTI` using Mathlib `sInf` on `ℝ`, plus `ordinaryValue` and `intermediateValue`. |
| [lean/Repetition/Bounds.lean](lean/Repetition/Bounds.lean) | Lower-bound obstructions (`linear_obstruction`, `binary_obstruction`, `necessary`) combining finite linear obstructions (`Circular/Threshold.lean`, `Circular/Small3Lower.lean`, `Circular/Four.lean`) and odd binary circles (`Intermediate/BinaryLower.lean`). |
| [lean/Intermediate/Binary.lean](lean/Intermediate/Binary.lean) | Endpoint construction for $n = 2$ ($L \ge 512$) via a 9-letter bridge on Thue–Morse factors and 256 residue certificates ([lean/Intermediate/BinaryCert.lean](lean/Intermediate/BinaryCert.lean)). |
| [lean/Intermediate/Ternary.lean](lean/Intermediate/Ternary.lean) | Endpoint construction for $n = 3$ ($L \ge 23$) from 809 checked initial circles ([lean/Intermediate/TernarySeeds.lean](lean/Intermediate/TernarySeeds.lean)) and variable-length substitutions of lengths 19 and 23. |
| [lean/Intermediate/Variable.lean](lean/Intermediate/Variable.lean) & [lean/Intermediate/Data/](lean/Intermediate/Data) | Pansiot-encoded binary substitutions with sparse extensions and 47 verified certificates (`V4`–`V50`) covering $4 \le n \le 50$, with slot-displacement medium-shift bounds ([lean/Intermediate/Medium.lean](lean/Intermediate/Medium.lean)) for $n \ge 17$. |
| [lean/Intermediate/IGridAll.lean](lean/Intermediate/IGridAll.lean) | Permuted-row grid constructions with two closed-permutation insertion schedules covering all $n \ge 51$, fed by an auxiliary $2(n-1)+1$-letter grid source ([lean/Intermediate/IGridTokenSource.lean](lean/Intermediate/IGridTokenSource.lean)). |
| [lean/Intermediate/Verified.lean](lean/Intermediate/Verified.lean) | Combines all alphabet regimes into `Intermediate.constructed` ($n \ge 3$) and `Intermediate.endpoint` ($n \ge 2$). |
| [lean/Repetition/Intermediate.lean](lean/Repetition/Intermediate.lean) | Proves `endpoint`, `strict_iff`, `intermediateBounds_eq`, `intermediate_threshold`, and `sharp_endpoint`. |
| [lean/Repetition.lean](lean/Repetition.lean) | Top-level theorems `all_alphabets`, `every_sufficiently_large_length`, `other_thresholds`, `same_three`, `currie_mol_rampersad`, and `binary`. |
| [lean/Audit.lean](lean/Audit.lean) | Expanded interface examples, `#print` of core definitions, `#check` of main theorems, and `#print axioms` for 24 key declarations across the library. |

## Verification

From the repository root (requires Lean 4.37.1, Python 3.10+, and a built Mathlib checkout at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` via `MATHLIB_DIR` or `../.tools/ma`):

```bash
python tools/verify_study.py studies/intermediate-circular-threshold
python tools/validate_repo.py --strict-clean
```

`tools/verify_study.py` invokes [scripts/verify.py](scripts/verify.py) (`build_mode: "custom"`), which scans every Lean source for forbidden escape hatches, compiles all 168 proof modules in parallel across the dependency DAG with `lean -DwarningAsError=true` into a temporary directory, audits `lean/Audit.lean` against the strict axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`), and replays all 168 modules with `leanchecker -v`. Set `LEAN_JOBS=1` for minimum memory usage, or higher (e.g. `LEAN_JOBS=4`) on multi-core machines.

Alternatively, [lean/lakefile.toml](lean/lakefile.toml) and [lean/lake-manifest.json](lean/lake-manifest.json) are included for standalone Lake builds inside `studies/intermediate-circular-threshold/lean/`.

## Scope, Priority & Audit Disclaimer

- Lean mechanically checks the formalized statements in `lean/` under `propext`, `Classical.choice`, and `Quot.sound`.
- **Out of scope**: The strong circular repetition threshold $\mathrm{CRT}_S(n)$ (requiring every positive length) and optimal/minimal length cutoffs $N$ are outside the scope of this formalization.
- **Prior partial results**: The binary value $\mathrm{CRT}_I(2) = 7/3$ is credited to Aberkane and Currie in Currie, Mol, and Rampersad (2019, p. 3); the ternary case $\mathrm{CRT}_I(3) = 7/4$ was proved by Currie, Mol, and Rampersad (2019, Theorem 3.3); and the weak threshold equality $\mathrm{CRT}_W(n) = \mathrm{RT}(n)$ for $n \ge 45$ was proved by Mol and Rampersad (2020). All cases $n \ge 2$ are formalized here for completeness in a single unified Lean development.
- **Literature search up to `2026-12-19`**: Checked arXiv, *The Electronic Journal of Combinatorics*, *RAIRO – ITA*, and web literature for Currie–Mol–Rampersad (2019, Section 1) and Mol–Rampersad (2020, Conjecture 1). No prior full resolution of $\mathrm{CRT}_I(n) = \mathrm{CRT}_W(n) = \mathrm{RT}(n)$ for all $n \ge 4$ was found as of `2026-12-19`.
- Alignment with the natural-language wording of the source articles and global literature priority are **not** guaranteed by formal verification alone. Adversarial audits, definition challenges, and simplifications are welcome — see [../../AI-CONTRIBUTING.md](../../AI-CONTRIBUTING.md).
