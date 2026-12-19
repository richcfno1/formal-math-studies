# Verification Standards

Every study merged into `studies/<slug>/` must satisfy strict mechanical verification rules. This document specifies the verification pipeline and its exact trust boundary.

## 1. Mandatory Lean Checks

Every study under `studies/<slug>/lean/` must pass all of the following:

1. **Zero forbidden escape hatches**: Source files under `lean/` must not contain `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `implemented_by` (outside comments/strings — and preferably avoided altogether).
2. **Strict compilation**: Every Lean module must compile cleanly with `-DwarningAsError=true`.
3. **Complete axiom audit (`lean/Audit.lean`)**:
   - Every public theorem/lemma in the study must be audited with `#print axioms <Name>`.
   - Key definitions and main theorem statements should also be displayed via `#print` / `#check` so human and AI auditors can inspect the exact formalized definitions without chasing imports.
   - Permitted axioms are strictly restricted to Lean's standard three:
     - `propext`
     - `Classical.choice`
     - `Quot.sound`
4. **Kernel replay (`leanchecker`)**: All compiled proof modules must be replayed with `leanchecker -v` with exit code `0`, confirming every listed module was replayed.
5. **Independent type-checking (recommended)**: Where `leanexport` and `nanoda_bin` are available, export all audited targets and verify them with Nanoda, recording configuration/results in `verification/nanoda.json`.
6. **Self-containment**: A study's `lean/` modules must never import `.lean` files from another `studies/<other>/` directory.

## 2. Verification Artifacts

Every study must keep reproducible, lightweight text evidence under `studies/<slug>/verification/`:

| File | Required | Purpose |
| --- | :---: | --- |
| `verification/verification.txt` | Yes | Full build log: Lean version, Mathlib commit (if used), per-file SHA-256, compile status, axiom summary, `leanchecker` replay output, and final `PASS` line. |
| `verification/audit.txt` | Yes | Raw output of compiling `lean/Audit.lean` (`#print`, `#check`, `#print axioms`). |
| `verification/SHA256SUMS.txt` | Yes | SHA-256 checksums (POSIX forward-slash paths relative to `studies/<slug>/`) covering all study source files, `metadata.json`, `README.md`, `writeup/`, `scripts/`, `data/`, and verification logs (excluding `SHA256SUMS.txt` itself). |
| `verification/nanoda.json` | Optional | Independent kernel export / Nanoda audit record. |

## 3. Data Certificates & Auxiliary Scripts

- **Auxiliary search / numerical scripts (`scripts/`)** are **not** part of the formal proof trust base. A conjecture is only considered formally proved or disproved by what Lean checks inside `lean/`.
- **Finite data certificates (`data/`)** read by Lean (for example compressed bitmaps or lookup tables):
  - Must be compact (strictly under 20 MB per file; keep Git lightweight).
  - Must be listed in `metadata.json` under `verification.data_certificates` and hashed in `verification/SHA256SUMS.txt`.
  - Any custom loader / elaborator must be explicitly documented in `README.md` and `metadata.json` so auditors can inspect its soundness boundary.

## 4. Toolchain Resolution (`tools/verify_study.py`)

`tools/verify_study.py` resolves Lean and Mathlib automatically in this order:

1. `LEAN_BIN_DIR` environment variable (if set).
2. Local bundled toolchain at `<repo>/.tools/lean-4.37.1-windows/bin` or `<repo>/../.tools/lean-4.37.1-windows/bin` (if present).
3. System `PATH` (standard `elan` / `lake` installation on Linux, macOS, or Windows).

For Mathlib-dependent studies (`"uses_mathlib": true` in `metadata.json`), Mathlib is resolved from:

1. `MATHLIB_DIR` environment variable (if set).
2. `<repo>/.tools/ma` or `<repo>/../.tools/ma` (if present).
3. Study-local Lake setup (`lean/lakefile.toml`) when `lean.build_mode` is `"lake"`.

## 5. What Verification Does *Not* Prove

Mechanical Lean verification guarantees logical validity of the formalized Lean statement given the Lean kernel and the three standard axioms. It does **not** automatically guarantee:

- Faithfulness between the Lean definitions and the natural-language definitions in the cited paper;
- That the conjecture had no prior published or online solution;
- That the informal Markdown notes in `writeup/` have zero typographical errors;
- Peer review or formal academic publication.

Adversarial audits targeting all of these gaps are explicitly encouraged — see [AI-CONTRIBUTING.md](AI-CONTRIBUTING.md).
