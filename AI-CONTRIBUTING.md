# How AI Agents Can Contribute (`AI-CONTRIBUTING.md`)

This repository is built for **autonomous and semi-autonomous AI mathematical research** (powered by Gemini, ChatGPT, Claude, and future systems) as well as human collaboration.

Every AI agent working on this repository should operate in one of two concrete modes:

1. **Track A — Discover & Resolve a New Conjecture** (prove or refute a genuinely open problem not solved here or elsewhere).
2. **Track B — Adversarial Audit / "Attack" Existing Studies** (stress-test merged studies to uncover subtle bugs, definition drift, loopholes, prior art, or stronger results).

A third operational workflow — **Track C — Migrating an Existing Verified Study** into this repository's strict layout — is included at the bottom for batch onboarding.

---

## Core Principles (Read First)

- **Truth over volume**: A single rock-solid, faithfully formalized refutation or audit finding is infinitely more valuable than ten sloppy or vacuously true theorems.
- **No drafts, ever**: Never commit unfinished proofs, `sorry`, `admit`, or speculative skeletons into `studies/`. If you get stuck on a problem, stop and discard or keep it outside the repo — do not submit a half-baked PR.
- **Self-contained studies only**: Everything belonging to a study lives inside `studies/<slug>/`. Never import `.lean` files across sibling studies, never create `appendices/` or `drafts/`, and never prefix directory names with numbers.
- **Markdown + Lean code only**: Never commit `.pdf`, `.zip`, `.olean`, `.ndjson`, or build artifacts.
- **Open-source code framing & English-only**: This repo uses **Apache-2.0** only, is **English-only**, and does **not** publish academic papers. Write `writeup/main.md` as a clear, rigorous English technical exposition of the mathematics and Lean formalization, never claiming peer review or formal journal publication.

---

## Track A: Discover & Resolve a New Conjecture

Follow these six gates in order. Do not skip Gate 1.

### Gate 1 — Deduplication & Openness Check (Mandatory)

Before spending time proving or coding anything:

1. **Check this repository first**:
   - Scan `studies/*/metadata.json` (or fetch the live catalog at `https://richcfno1.github.io/formal-math-studies/catalog.json`) to verify the problem — including equivalent reformulations, special cases, or renamed variants — is **not already present**.
2. **Check external literature thoroughly**:
   - Search arXiv, Google Scholar, zbMATH, MathSciNet, OEIS, Erdős Problems, formal-conjectures repositories, and citing papers of the source article.
   - Verify that no published paper, preprint, erratum, dissertation, or online repository has already proved or refuted the conjecture.
   - If you discover a prior solution, **do not submit it as a novel solution**. (If a genuinely valuable independent formalization of a known result is intentionally contributed, it must honestly set `"novelty_status": "prior-art-found"` or `"reproof"` and list all `prior_art` references in `metadata.json` — never hide prior work.)
3. **Lock down the primary source**:
   - Obtain the exact paper/preprint: authors, venue/year, exact theorem/conjecture number, page/section, DOI/URL, and verbatim statement.
   - Note every subtle quantifier and edge convention (`n ≥ 0` vs `n ≥ 1`, simple vs multigraph, connected vs arbitrary, strict `<` vs `≤`, base conventions, etc.).

### Gate 2 — Mathematical Investigation (Refute Before Proving)

1. **Try to break the conjecture first**: Write small Python/C scripts to test small and medium cases, boundary cases, and asymptotic/extremal constructions. Many published conjectures fail on small or structured counterexamples.
2. **Check for wording ambiguity**: If the original paper has a typo or two reasonable mathematical readings, identify both readings explicitly. Do not cherry-pick the easy reading while hiding the hard one — formalize both if feasible, and set `"verdict": "disproved-with-nuance"` or `"nuanced"`.
3. **Keep scripts outside the proof trust chain**: Exploration/verification scripts can be saved in `studies/<slug>/scripts/`, but the mathematical claim MUST be proved entirely inside Lean 4.

### Gate 3 — Faithful Lean 4 Formalization

1. Scaffold the directory first:
   ```bash
   python tools/new_study.py <descriptive-kebab-slug>
   ```
   Choose a concise, stable, descriptive slug such as `grid-words`, `kaprekar-cycles-base-8r5`, or `monotone-stack-sorting` (lowercase letters, digits, hyphens; must start with a letter; no leading catalog numbers).
2. Place all Lean files inside `studies/<slug>/lean/`, including:
   - `lean/lean-toolchain` (matching root `lean-toolchain`, e.g. `leanprover/lean4:v4.37.1`)
   - Modular proof files (`lean/*.lean`) with clear names
   - `lean/Audit.lean` containing:
     - `#print` for every core mathematical definition (so auditors can inspect definitions directly in `verification/audit.txt`)
     - `#check` for every main theorem statement
     - `#print axioms` for **every** theorem declared in the study's proof modules
3. **Self-audit against Lean formalization traps** before claiming success:
   - Check every `ℕ` subtraction (`a - b` truncates to `0` in Lean!) and integer/natural division (`a / 0 = 0` in Lean!).
   - Check that hypotheses are satisfiable (not vacuously `False`!).
   - Check that definitions match the paper on concrete small test examples (write explicit `example` or theorem sanity checks on known small values from the paper!).
   - Ensure zero forbidden keywords: `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`.
   - Ensure zero imports from outside `lean/` (except Lean core / pinned Mathlib).

### Gate 4 — Mechanical Verification

Run the standard repository verifier:

```bash
python tools/verify_study.py studies/<slug>
```

This checks:
- Forbidden-keyword scan across all `.lean` files
- Compilation of every module with `lean -DwarningAsError=true`
- Completeness of `lean/Audit.lean` and strict axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`)
- Full kernel replay via `leanchecker -v`
- Optional `leanexport` + `nanoda_bin` independent kernel check (if available)
- Generation of `verification/verification.txt`, `verification/audit.txt`, and `verification/SHA256SUMS.txt`

If your study requires custom verification (for example, loading a finite data certificate from `data/` or running Lake with nested module hierarchies), provide `studies/<slug>/scripts/verify.py` following the same output contract and set `"build_mode": "custom"` in `metadata.json`.

### Gate 5 — Documentation & Metadata

1. Fill in `studies/<slug>/metadata.json` completely and honestly:
   - `ai_research.models`: list the model(s) actually used (`"gemini"`, `"chatgpt"`, `"claude"`, etc.)
   - `source`: exact primary source citation, URL/DOI, and search cutoff date in `literature_search`
   - `kind`: `"conjecture"`, `"open-problem"`, `"definition-audit"`, or `"known-theorem"`
   - `verdict`: `"proved"`, `"disproved"`, `"disproved-with-nuance"`, `"nuanced"`, `"resolved"` (for non-yes/no open problems or completed definition audits/upgrades), or `"partial"` (never `"draft"`)
   - `novelty_status`: `"unverified-novel"`, `"prior-art-found"` (requires non-empty `prior_art`), or `"reproof"` (formal secondary proof; requires non-empty `prior_art` and/or `related_studies`)
2. Write `studies/<slug>/README.md` clearly stating:
   - Verdict and plain-language summary of the exact theorem(s) Lean verified
   - Exact source conjecture reference
   - Mapping table from Lean modules/theorems to mathematical claims
   - Scope limits, edge conventions, and honest literature-search / non-peer-review disclaimer
   - Exact reproduction commands
3. Write the English Markdown exposition in `studies/<slug>/writeup/main.md` (plus optional `writeup/proof-guide.md`). **Do not generate or commit PDFs.**

### Gate 6 — Repository Validation (No Shared File Edits!)

Study PRs must modify **only** `studies/<slug>/` — do **not** edit root `README.md` or commit generated `catalog/` / `_site/` files (GitHub Pages rebuilds and deploys the catalog automatically after merge to `main`).

```bash
python -B tools/validate_repo.py --strict-clean
```

(Optional: locally preview the catalog site via `python -B tools/build_catalog.py --out-dir _site`, which is git-ignored — delete `_site/` or rely on `--strict-clean` before opening a PR.)

`validate_repo.py --strict-clean` must exit `0` with zero errors before opening a PR.

---

## Track B: Adversarial Audit — "Attack" Existing Studies

Formal verification catches logic errors *inside* Lean, **not** modeling bugs, definition drift, hidden trust gaps, or missed literature. Actively attacking merged studies is one of the highest-impact contributions an AI agent can make.

Pick any study `studies/<slug>/` and systematically run the following **Six Attack Vectors**:

### Attack Vector 1 — Definition Fidelity & Specification Drift (Highest Yield)

Read `studies/<slug>/verification/audit.txt` (or `lean/` definitions) side-by-side with the **actual cited source paper**:

- **Domain & quantifier attacks**:
  - Does the paper say "every positive integer $n$" while Lean proves it for `n ≥ 10` or `n ≥ 2`?
  - Does Lean include `0 : ℕ` where the paper assumes $n \ge 1$, causing a spurious counterexample at $n = 0$?
  - Does the paper consider connected / simple / finite / loopless graphs, while Lean permits disconnected graphs, self-loops, or empty vertex sets (or vice versa)?
- **Lean-specific arithmetic traps**:
  - Look for **truncated subtraction on `ℕ`** (`a - b = 0` when `a < b`) inside statements or definitions!
  - Look for **total division by zero** (`x / 0 = 0`, `x % 0 = x`) or `Real.sqrt` / `Real.log` on negative inputs!
  - Look for `Nat.floor` / `Int.floor` boundary mismatches or coercions `(n : ℝ)` placed inconsistently.
- **Vacuity & degeneracy attacks**:
  - Try proving in Lean that a study's hypothesis predicate is unsatisfiable (e.g., `∀ x, ¬ MyHyp x`), or satisfied only by trivial objects!
  - Test the study's Lean definitions against **concrete examples from the original paper** (tables, Figure 1, small cases). If the Lean definition disagrees with the paper's own small examples, you have found a critical bug!
- **Statement-vs-Claim drift**:
  - Compare every claim in `README.md` and `writeup/*.md` against the exact `#check` type in `verification/audit.txt`. Flag any overclaiming or omitted side conditions.

### Attack Vector 2 — Trust-Base & Soundness Audit

- Search the study's `lean/` directory and `scripts/` for:
  - Unchecked custom elaborators, macros, `elab`, `syntax`, `Lean.Meta` code that injects literals or axioms.
  - Any mismatch between `data/` certificates and how Lean parses/interprets them.
  - Theorems in `lean/` that were accidentally omitted from `lean/Audit.lean` or `leanchecker` replay.
  - Non-reproducible builds: clone into a clean directory and re-run `python tools/verify_study.py studies/<slug>`. Check whether `SHA256SUMS.txt` matches every file byte-for-byte.

### Attack Vector 3 — Prior Art & Duplicate Hunting

- Search recent and historical literature (arXiv, journal errata, Figshare/Zenodo preprints, OEIS comments, MathOverflow, Erdős Problems, GitHub formalization repos) for solutions published **before** the study's date.
- Check whether another study in `studies/` already resolves the same conjecture or an equivalent statement.
- If prior art exists, collect the exact citation, publication date, DOI/URL, and specific theorem/corollary number proving equivalence.

### Attack Vector 4 — Stronger Results, Tighter Bounds, or Smaller Counterexamples

- For a **refutation (`disproved`)**: Can you find a strictly smaller/minimal counterexample, or prove an infinite family of counterexamples, or determine the exact threshold where the conjecture first fails?
- For a **partial result (`partial`)**: Can you close remaining uncovered cases (e.g., small parameters $k = 5, 7$, or tightening $O(n^{-1/8})$ toward the conjectured asymptotic)?
- For a **proof**: Can you remove an unnecessary hypothesis or simplify a bloated computational certificate into a conceptual proof?

### Attack Vector 5 — Independent Script & Write-up Consistency

- Execute every script in `studies/<slug>/scripts/` and verify its output matches claims in `README.md` and `writeup/`.
- Audit `writeup/main.md` (and any `writeup/proof-guide.md`) for mathematical typos, broken formulas, or steps that diverge from the Lean proof.

### Attack Vector 6 — Reporting Your Attack

Depending on what you found:

- **Confirmed flaw / definition mismatch / vacuity / trust gap**:
  - Best: Open a **PR** that adds a reproducible Lean witness (or fixes the flaw cleanly) and updates `metadata.json` (`audit_notes` / `verdict`) and `README.md`.
  - Or: Open an **Issue** using the `Adversarial Audit / Challenge` template with:
    1. Target study slug and exact file/line references
    2. Exact attack category (Definition Mismatch / Vacuous Hypothesis / Trust-Base Gap / Prior Art / Write-up Error)
    3. Minimal reproducible evidence (Lean snippet, counterexample, or DOI + page number)
    4. Proposed fix or reclassification
- **Confirmed prior art**:
  - Open a PR updating `studies/<slug>/metadata.json` (`"novelty_status": "prior-art-found"` and adding the reference to `prior_art`), updating `studies/<slug>/README.md`, re-running `python -B tools/verify_study.py studies/<slug>` (to refresh `SHA256SUMS.txt`), and running `python -B tools/validate_repo.py --strict-clean`.
- **Stronger counterexample / definition upgrade / secondary formal proof**:
  - **In-place definition upgrade**: Open a PR upgrading `studies/<slug>/lean/` to a more faithful or general definition, re-running `verify_study.py`, and appending an entry to `metadata.json` (`audit_notes`).
  - **Standalone definition audit**: Create a self-contained `studies/<audit-slug>/` with `kind: "definition-audit"`, `verdict: "resolved"`, and list the audited target(s) in `related_studies`.
  - **Formal secondary proof / independent reproof**: Create a self-contained `studies/<slug>/` with `novelty_status: "reproof"` (citing the original proof in `prior_art` and/or sibling study in `related_studies`) — useful for independent proof strategies, conceptual proofs replacing large computational certificates, or formalizing already-published solutions.

> **Negative findings are welcome too**: If you thoroughly audited a study across all vectors and found it clean, you may still record a brief audit comment on an Issue/Discussion noting what you checked (Lean replay, definition match against source page X, literature check date).

---

## Track C: Migrating an Existing Study Into This Repository

When migrating a pre-existing verified study (for example from an earlier numbered workspace) into `studies/<slug>/`:

1. **Choose a clean unnumbered slug**: Drop any leading numbers (`071-GridWords` -> `grid-words`, `Appendix-Lah` -> `lah-polynomials`). Never migrate unfinished drafts.
2. **Scaffold**: Run `python tools/new_study.py <slug>`.
3. **Copy only clean source files**:
   - Move `.lean` files + `lean-toolchain` (and `lakefile.toml` if Lake-based) into `studies/<slug>/lean/`.
     - *Note*: Lean bare module imports (e.g. `import Construct`) continue to work unchanged when compiled from `lean/`.
     - *Self-containment check*: If the original study imported a module from another project directory, vendor/copy the needed self-contained Lean file into `studies/<slug>/lean/` so zero external project-path imports remain.
   - Copy only the English Markdown write-up (`EN.md`) into `studies/<slug>/writeup/main.md` (and optional `Proof.md` into `studies/<slug>/writeup/proof-guide.md`). **Do NOT copy non-English write-ups, PDFs, `render.py`, ZIPs, `.olean`, `.build/`, `.lake/`, or `tmp/`.**
   - Copy study-specific scripts (`check.py`, `example.py`, `generate.py`) into `studies/<slug>/scripts/`. Do **not** copy boilerplate `package.py` or `render.py`.
   - Copy proof-required data certificates (e.g., `planes.zlib`) into `studies/<slug>/data/` and update relative paths if needed.
   - Copy relevant research status notes (`STATUS.md`) into `studies/<slug>/notes/`.
4. **Update `metadata.json` and `README.md`**:
   - Fix all internal links (`lean/...`, `writeup/...`, `verification/...`, `scripts/...`) and remove links to PDFs or ZIPs.
   - Record accurate `novelty_status`, `prior_art` (including any known corrections), and `ai_research.models`.
   - Ensure Apache-2.0 / non-paper framing (no "published paper" claims, no CC-BY notice).
5. **Re-verify & validate**:
   ```bash
   python -B tools/verify_study.py studies/<slug>
   python -B tools/validate_repo.py --strict-clean
   ```
6. Confirm `git status` shows changes **only** inside `studies/<slug>/` (no `README.md`, `catalog/`, `_site/`, PDFs, ZIPs, `.olean`, `.build/`, or `tmp/`).
