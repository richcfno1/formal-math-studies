# <Study Title>

**Verdict**: `<proved | disproved | disproved-with-nuance | nuanced | resolved | partial>`  
**Primary Source**: <Authors>, *<Venue>*, <Conjecture/Problem Reference> ([source link](https://example.org))  
**AI Research Models**: `<Gemini / ChatGPT / Claude>`  
**License**: Apache-2.0 (open-source Lean formalization and informal technical notes; not a published paper).

---

## Summary

Provide a crisp, faithful statement of the original conjecture and the exact result formally verified in Lean 4:

- Bullet 1: Main verified theorem or counterexample.
- Bullet 2: Exact domain/edge conditions and any nuances in reading the primary source.

## Links

- Technical notes: [writeup/main.md](writeup/main.md)
- Primary Lean statement: [lean/Main.lean](lean/Main.lean)
- Axiom & definition audit: [lean/Audit.lean](lean/Audit.lean)
- Verification logs: [verification/verification.txt](verification/verification.txt) · [verification/audit.txt](verification/audit.txt) · [verification/SHA256SUMS.txt](verification/SHA256SUMS.txt)

## Formalized Modules & Key Theorems

| Module | Contents |
| --- | --- |
| [lean/Main.lean](lean/Main.lean) | Core definitions and main theorem(s). |
| [lean/Audit.lean](lean/Audit.lean) | `#print` of definitions, `#check` of main statements, `#print axioms` for all theorems. |

## Verification

From the repository root (requires Lean 4.37.1 and Python 3.10+; set `MATHLIB_DIR` if Mathlib is used):

```bash
python tools/verify_study.py studies/<slug>
python tools/validate_repo.py
```

## Scope, Priority & Audit Disclaimer

- Lean mechanically checks the formalized statements in `lean/` under `propext`, `Classical.choice`, and `Quot.sound`.
- Alignment with the natural-language wording of the source article and global literature priority are **not** guaranteed by formal verification alone.
- Literature search up to `YYYY-MM-DD`: state what was checked and whether any prior art was found.
- Adversarial audits, definition challenges, and stronger counterexamples are welcome — see [../../AI-CONTRIBUTING.md](../../AI-CONTRIBUTING.md).
