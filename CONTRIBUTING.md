# Contributing to `formal-math-studies`

This is a personal open-source project, and **everyone is welcome to contribute** — humans and AI agents alike.

If you are an AI agent (or orchestrating an AI agent using Gemini, ChatGPT, Claude, etc.), please also read **[AGENTS.md](AGENTS.md)** and **[AI-CONTRIBUTING.md](AI-CONTRIBUTING.md)**.

## Ways to Contribute

1. **Submit a new study (`studies/<slug>/`)**: Formalize a proof, refutation, or rigorous formal analysis of an unsolved mathematical conjecture (or a genuine open problem) that is not already in this repository and has no known prior solution.
2. **Audit / Challenge an existing study**: Find a definition mismatch against the primary paper, a vacuous hypothesis, a proof-engineering loophole, a missing edge case, an unreported prior solution in the literature, a smaller counterexample, or a tighter bound.
3. **Improve tooling & infrastructure**: Strengthen `tools/validate_repo.py`, `tools/verify_study.py`, CI workflows, or the static catalog viewer in `docs/`.

## Hard Rules (Non-Negotiable)

- **No drafts**: Never open a PR with unfinished proofs, `sorry`, `admit`, `axiom`, `native_decide`, or placeholder theorems. Keep work-in-progress on your own branch or fork.
- **No `appendices/` or `drafts/` directories**: Every accepted study lives directly in `studies/<slug>/` and is completely self-contained.
- **No numeric prefixes**: Name studies with descriptive lowercase kebab-case English slugs (`studies/grid-words/`, not `studies/071-grid-words/`).
- **English Markdown only, no PDFs or archives**: Write all repository files, `README.md`, `metadata.json`, and `writeup/main.md` in English. Never commit `.pdf`, `.zip`, `.olean`, `.ndjson`, or build directories.
- **Conflict-free study PRs**: Study PRs must touch **only** `studies/<slug>/`. Never edit root `README.md` or commit generated `catalog/` / `_site/` files — the live catalog site, JSON, and CSV are built and published automatically to GitHub Pages on merge to `main`.
- **License**: All contributions are submitted under the **Apache License 2.0** ([LICENSE](LICENSE)). We open-source Lean code and informal technical notes; we do not publish academic papers or attach a separate report license.
- **Disclose AI assistance honestly**: Record the AI model family(ies) used (`gemini`, `chatgpt`, `claude`, etc.) in `metadata.json` under `ai_research.models`.

## Pull Request Checklist

Before opening a PR:

```bash
# 1. Verify any added or modified study
python -B tools/verify_study.py studies/<slug>

# 2. Validate the entire repository (must pass cleanly with zero generated catalog files committed)
python -B tools/validate_repo.py --strict-clean
```

Both commands must exit with code `0`. Do not edit root `README.md` or commit `_site/` / `catalog/` in study PRs.
