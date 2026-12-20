# Agent Instructions (`AGENTS.md`)

Welcome, AI agent. Before creating, migrating, or auditing any study in this repository, read **[AI-CONTRIBUTING.md](AI-CONTRIBUTING.md)** in full.

## Non-Negotiable Repository Invariants

1. **Directory layout**: Every study lives at `studies/<slug>/` and MUST be 100% self-contained (zero imports from other `studies/*`).
2. **Slug naming**: Lowercase ASCII kebab-case matching `^[a-z][a-z0-9]*(?:-[a-z0-9]+)*$` (3–64 chars). **Never** use numeric prefixes like `01-` or `071-`.
3. **Forbidden directories & files**:
   - No `drafts/` directory and no unfinished/partial drafts anywhere.
   - No `appendices/` directory.
   - No `.pdf`, `.zip`, `.olean`, `.ilean`, `.ndjson`, `.build/`, `.lake/`, `tmp/`, `catalog/`, or `_site/` committed.
   - **Conflict-free study PRs**: When adding or updating a study, modify **only** `studies/<slug>/` — never edit root `README.md` or commit generated catalog files (GitHub Pages builds and deploys the catalog automatically on merge to `main`).
4. **License & framing**: Apache-2.0 only ([LICENSE](LICENSE)). Never add CC-BY or paper-publication licenses, and never frame Markdown notes under `writeup/` as published academic papers.
5. **Lean soundness**:
   - Compile with `-DwarningAsError=true`.
   - Zero `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`.
   - Allowed axioms strictly subset of `{propext, Classical.choice, Quot.sound}`.
   - Full `leanchecker` replay required; `lean/Audit.lean` must check all theorems.
6. **Required files per study**:
   - `studies/<slug>/README.md`
   - `studies/<slug>/metadata.json` (must pass `tools/schema/metadata.schema.json`)
   - `studies/<slug>/lean/` (`*.lean`, `Audit.lean`, `lean-toolchain`)
   - `studies/<slug>/writeup/` (`main.md` required, optional `proof-guide.md`; English Markdown only)
   - `studies/<slug>/verification/` (`verification.txt`, `audit.txt`, `SHA256SUMS.txt`)
7. **Always run before finishing**:
   ```bash
   python -B tools/verify_study.py studies/<slug>
   python -B tools/validate_repo.py --strict-clean
   ```

## Two Primary Missions for AI Agents

- **Track A — New Study**: Confirm the problem is unsolved (check `studies/*/metadata.json` or the live catalog at `https://richcfno1.github.io/formal-math-studies/catalog.json`, plus external literature), formalize cleanly in Lean 4, verify, and package under `studies/<slug>/`.
- **Track B — Adversarial Audit ("Attack")**: Rigorously attack existing studies in `studies/*/` for definition mismatches, Lean-specific edge bugs (`Nat` subtraction, division by zero, vacuous hypotheses), trust-base gaps, unreported prior art, or stronger counterexamples.

Full procedures, checklists, and attack playbooks are in **[AI-CONTRIBUTING.md](AI-CONTRIBUTING.md)**.
