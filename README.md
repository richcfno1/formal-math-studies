# formal-math-studies

Open-source Lean 4 formalizations of mathematical studies — proofs, refutations, open-problem resolutions, definition audits/upgrades, and formal secondary proofs produced through AI-automated mathematical research.

**Browse the live catalog (GitHub Pages):** [https://richcfno1.github.io/formal-math-studies/](https://richcfno1.github.io/formal-math-studies/) · [catalog.json](https://richcfno1.github.io/formal-math-studies/catalog.json) · [catalog.csv](https://richcfno1.github.io/formal-math-studies/catalog.csv) · [Browse `studies/` directly](studies/)

---

## Project Nature & Attribution

- **Personal project, open to everyone**: This is a personal project, and contributions from anyone are warmly welcome — whether you are hunting for flaws, definition mismatches, prior art, or stronger counterexamples in existing studies, or submitting formalizations of brand-new problems.
- **AI-automated research**: All studies in this repository are generated through AI-automated mathematical research powered by **Gemini**, **ChatGPT**, or **Claude**, and mechanically checked by Lean 4.
- **Want an AI agent to contribute?** Read [AGENTS.md](AGENTS.md) and the full playbook in [AI-CONTRIBUTING.md](AI-CONTRIBUTING.md) (covers both solving unsolved problems and adversarially auditing existing studies).

## License & Non-Publication Notice

- **License**: This repository is released under the **Apache License 2.0** ([LICENSE](LICENSE)) for open-source Lean code and repository tooling.
- **Not a paper publication**: This repository **intentionally does not declare a separate paper/report license** (such as CC-BY), **does not publish academic papers**, and **does not store PDFs**. Markdown files inside `writeup/` are informal technical notes accompanying the Lean source code — not peer-reviewed manuscripts or formal preprints.
- **Verification boundary**: Lean checks the formal propositions written in `lean/`. Alignment with a source paper's natural-language wording, edge conventions, and literature priority always require independent human or adversarial scrutiny.

---

## Repository Rules (Enforced by CI)

1. **Every study is self-contained under `studies/<slug>/`** — no `appendices/` folder, no cross-study Lean imports.
2. **Descriptive kebab-case names only** — no numeric prefixes (use `studies/grid-words/`, not `studies/071-grid-words/`), because the collection is open-ended.
3. **No drafts allowed** — no `drafts/` directory and no incomplete/unverified submissions. Every merged study must compile with `-DwarningAsError=true`, contain zero `sorry`/`axiom`/`admit`/`native_decide`, depend only on `propext`, `Classical.choice`, and `Quot.sound`, and pass kernel replay.
4. **English Markdown only, no PDFs or archives** — all documentation and technical notes are written in English Markdown; no `.pdf`, `.zip`, `.olean`, `.ndjson`, or build caches in Git.
5. **Conflict-free study PRs** — study PRs must **only** touch `studies/<slug>/`. Do **not** edit `README.md` or commit generated `catalog/` / `_site/` directories; the live catalog site, JSON, and CSV are built and deployed automatically to GitHub Pages on every merge to `main`.

---

## Repository Layout

```text
formal-math-studies/
├── README.md                  # Static repository overview and live catalog links
├── LICENSE                    # Apache-2.0 (open-source Lean code & tooling only)
├── AGENTS.md                  # Quick entrypoint for coding/research AI agents
├── AI-CONTRIBUTING.md         # Full AI playbook: solve new problems OR attack existing studies
├── CONTRIBUTING.md            # Contribution rules and PR workflow
├── VERIFICATION.md            # Formal verification standards and trust boundary
├── lean-toolchain             # Default pinned Lean 4 version
├── mathlib-pin.txt            # Default pinned Mathlib commit
├── studies/                   # Single source of truth: all self-contained studies (studies/<slug>/)
├── templates/study-template/  # Reference skeleton for new studies
├── docs/                      # Static catalog UI template deployed to GitHub Pages
└── tools/                     # Stdlib-only Python tools for scaffolding, verification, validation, site build
```

Each study in `studies/<slug>/` follows this exact structure:

```text
studies/<slug>/
├── README.md                  # [required] Summary, primary source citation, theorem table, how to verify
├── metadata.json              # [required] Structured metadata validated against tools/schema/metadata.schema.json
├── lean/                      # [required] Self-contained Lean 4 source files + Audit.lean + lean-toolchain
├── writeup/                   # [required] English Markdown technical notes (main.md, optional proof-guide.md)
├── verification/              # [required] verification.txt, audit.txt, SHA256SUMS.txt, optional nanoda.json
├── scripts/                   # [optional] Study-specific numerical checks, generators, or custom verify.py
├── data/                      # [optional] Compact proof-required data certificates (e.g. .zlib, < 20 MB)
└── notes/                     # [optional] Scope boundaries, status notes, or audit history
```

---

## Supported Study Types (All Self-Contained in `studies/<slug>/`)

Instead of splitting work into `appendices/` or separate repos, every completed formalization lives in `studies/<slug>/` and declares its role via two orthogonal `metadata.json` fields (`kind` and `novelty_status`):

- **Conjectures (`kind: "conjecture"`)**: Proved, disproved, nuanced, or partial formal resolutions of published conjectures.
- **Open Problems (`kind: "open-problem"`)**: Complete formal theorems answering problems/questions originally posed as open in the literature (using `verdict: "resolved"` for non-yes/no characterizations; never unfinished stubs).
- **Definition Audits & Upgrades (`kind: "definition-audit"` or PR upgrades)**: Either a standalone audit study proving equivalence/divergence between formal and textbook/paper definitions (linking targets in `related_studies`), or an in-place PR upgrading an existing study's definitions with an entry in `audit_notes`.
- **Formal Secondary Proofs / Reproofs (`novelty_status: "reproof"` or `"prior-art-found"`, optionally `kind: "known-theorem"`)**: Independent Lean formalizations, simpler conceptual reproofs, or tighter counterexamples for already-solved results — explicitly citing prior proofs in `prior_art` and/or sibling studies in `related_studies`.

## Quick Start

All repository tools require only **Python 3.10+** (standard library only, no `pip install`).

```bash
# 1. Scaffold a new study skeleton
python -B tools/new_study.py my-study-slug

# 2. Verify a single study with Lean 4 + axiom audit + leanchecker replay
python -B tools/verify_study.py studies/my-study-slug

# 3. Validate repository structure, metadata schema, checksums, and forbidden files
python -B tools/validate_repo.py --strict-clean

# 4. (Optional) Build and preview the static catalog site locally (git-ignored)
python -B tools/build_catalog.py --out-dir _site
python -m http.server -d _site
```
