## Contribution Type

- [ ] **New Study** (`studies/<slug>/` — complete, verified proof or refutation of an open conjecture)
- [ ] **Adversarial Audit / Challenge Fix** (definition mismatch, vacuity, trust-base flaw, prior art update, or tighter result)
- [ ] **Tooling / Infrastructure**

## Summary

- Target study slug (if applicable): `<slug>`
- Primary source reference (authors, venue, conjecture number, URL/DOI):
- Verdict & novelty status:
- AI model family(ies) used (`gemini` / `chatgpt` / `claude` / `other` / human-only):

## Mandatory Checklist

- [ ] **Not a draft**: All proofs are complete; zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `implemented_by`.
- [ ] **Self-contained**: Everything for the study lives inside `studies/<slug>/` with lowercase kebab-case slug (no leading numbers, no `appendices/`, no `drafts/`, no cross-study Lean imports).
- [ ] **English Markdown + Lean code only**: All docs and `writeup/main.md` are written in English; zero `.pdf`, `.zip`, `.olean`, `.ndjson`, or build cache files included.
- [ ] **Apache-2.0 / non-paper framing**: Submitted under `LICENSE` (Apache-2.0) without adding any separate paper/report license or peer-reviewed publication claims.
- [ ] **Conflict-free scope** (for study PRs): Only files under `studies/<slug>/` are modified (no edits to root `README.md` and no committed `catalog/` or `_site/` files; GitHub Pages rebuilds the catalog automatically on merge).
- [ ] **Deduplication & prior art** (for new studies): Checked `studies/*/metadata.json` (or the live catalog) and external literature; recorded search date and scope honestly in `metadata.json`.
- [ ] **Verified locally**:
  - `python -B tools/verify_study.py studies/<slug>` passed (including `leanchecker` replay and allowed axioms only)
  - `python -B tools/validate_repo.py --strict-clean` passed with 0 errors
