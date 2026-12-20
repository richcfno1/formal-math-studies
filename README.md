# formal-math-studies

Open-source Lean 4 formalizations of mathematical studies — proofs, refutations, open-problem resolutions, definition audits/upgrades, and formal secondary proofs produced through AI-automated mathematical research.

---

## Project Nature & Attribution

- **Personal project, open to everyone**: This is a personal project, and contributions from anyone are warmly welcome — whether you are hunting for flaws, definition mismatches, prior art, or stronger counterexamples in existing studies, or submitting formalizations of brand-new problems.
- **AI-automated research**: All studies in this repository are generated through AI-automated mathematical research powered by **Gemini**, **ChatGPT**, or **Claude**, and mechanically checked by Lean 4.
- **Want an AI agent to contribute?** Read [AGENTS.md](AGENTS.md) and the full playbook in [AI-CONTRIBUTING.md](AI-CONTRIBUTING.md) (covers both solving unsolved conjectures and adversarially auditing existing studies).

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

---

## Repository Layout

```text
formal-math-studies/
├── README.md                  # Repository overview and auto-generated study index
├── LICENSE                    # Apache-2.0 (open-source Lean code & tooling only)
├── AGENTS.md                  # Quick entrypoint for coding/research AI agents
├── AI-CONTRIBUTING.md         # Full AI playbook: solve new problems OR attack existing studies
├── CONTRIBUTING.md            # Contribution rules and PR workflow
├── VERIFICATION.md            # Formal verification standards and trust boundary
├── lean-toolchain             # Default pinned Lean 4 version
├── mathlib-pin.txt            # Default pinned Mathlib commit
├── studies/                   # All self-contained studies (studies/<slug>/)
├── templates/study-template/  # Reference skeleton for new studies
├── catalog/                   # Auto-generated machine-readable index (JSON / CSV)
├── docs/                      # Static browser for searching studies (GitHub Pages)
└── tools/                     # Stdlib-only Python tools for scaffolding, verification, validation, catalog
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
- **Open Problems (`kind: "open-problem"`)**: Formal resolutions of open questions / problems (including non-yes/no characterizations using `verdict: "resolved"`).
- **Definition Audits & Upgrades (`kind: "definition-audit"` or PR upgrades)**: Either a standalone audit study proving equivalence/divergence between formal and textbook/paper definitions (linking targets in `related_studies`), or an in-place PR upgrading an existing study's definitions with an entry in `audit_notes`.
- **Formal Secondary Proofs / Reproofs (`novelty_status: "reproof"` or `"prior-art-found"`, optionally `kind: "known-theorem"`)**: Independent Lean formalizations, simpler conceptual reproofs, or tighter counterexamples for already-solved results — explicitly citing prior proofs in `prior_art` and/or sibling studies in `related_studies`.

## Quick Start

All repository tools require only **Python 3.10+** (standard library only, no `pip install`).

```bash
# 1. Scaffold a new study skeleton
python tools/new_study.py my-conjecture-slug

# 2. Verify a single study with Lean 4 + axiom audit + leanchecker replay
python tools/verify_study.py studies/my-conjecture-slug

# 3. Validate repository structure, metadata schema, checksums, and forbidden files
python tools/validate_repo.py

# 4. Regenerate catalog/index.json, catalog/index.csv, and the index table below
python tools/build_catalog.py
```

---

## Studies Catalog

<!-- CATALOG:START -->
**43** total · 28 `proved` · 9 `disproved` · 4 `disproved-with-nuance` · 2 `nuanced` — browse interactively in [docs/index.html](docs/index.html) or [catalog/index.json](catalog/index.json).

| Study | Verdict | Novelty | Primary Source | AI Models | Lean & Notes |
| --- | --- | --- | --- | --- | --- |
| [Strict monotonicity of the hitting time index of broom graphs](studies/broom-hitting-time-monotonicity/README.md) | `proved` | `unverified-novel` | [A. Petojević, J. L. Palacios et al., Unnumbered monotonicity conjecture at the end of Section 3, p. 13](https://doi.org/10.3390/math14122174) | chatgpt | [Lean](studies/broom-hitting-time-monotonicity/lean/Trajectory.lean) · [Audit](studies/broom-hitting-time-monotonicity/verification/audit.txt) · [Notes](studies/broom-hitting-time-monotonicity/writeup/main.md) |
| [A counterexample to ISI energy monotonicity for broom-like graphs](studies/broom-isi-energy/README.md) | `disproved` | `unverified-novel` | [F. Jamal, N. Chbili et al., Conjecture 1, p. 8](https://doi.org/10.3390/math13152346) | chatgpt | [Lean](studies/broom-isi-energy/lean/Counterexample.lean) · [Audit](studies/broom-isi-energy/verification/audit.txt) · [Notes](studies/broom-isi-energy/writeup/main.md) |
| [Counting canyon polycubes with and without a rectangular base](studies/canyon-polycube-asymptotics/README.md) | `disproved-with-nuance` | `unverified-novel` | [C. Carré, N. Debroux et al., Conjecture 13, p. 19](https://cs.uwaterloo.ca/journals/JIS/VOL18/Dubernard/dub4.pdf#page=19) | chatgpt | [Lean](studies/canyon-polycube-asymptotics/lean/Journal.lean) · [Audit](studies/canyon-polycube-asymptotics/verification/audit.txt) · [Notes](studies/canyon-polycube-asymptotics/writeup/main.md) |
| [Strong orientations need not maximize the Wiener index of a chordal graph](studies/chordal-wiener-orientations/README.md) | `disproved` | `unverified-novel` | [M. Knor, R. Škrekovski et al., Conjecture 8.5, p. 343, restated as Conjecture 4.5 in the authors’ 2024 survey](https://dlib.si/stream/URN%3ANBN%3ASI%3ADOC-IQX3HB6W/559c64df-25b6-4c59-861b-d26f0e4f8eb7/PDF#page=17) | chatgpt | [Lean](studies/chordal-wiener-orientations/lean/Refutation.lean) · [Audit](studies/chordal-wiener-orientations/verification/audit.txt) · [Notes](studies/chordal-wiener-orientations/writeup/main.md) |
| [The sharp bound for cross-intersecting matchings of triples](studies/cross-intersecting-triple-matchings/README.md) | `disproved` | `unverified-novel` | [Z. Füredi, A. Imolay et al., Unnumbered zero-error conjecture following Lemma 7, equation (2.1), Section 2.2, p. 5](https://doi.org/10.37236/14969) | chatgpt | [Lean](studies/cross-intersecting-triple-matchings/lean/Sharp.lean) · [Audit](studies/cross-intersecting-triple-matchings/verification/audit.txt) · [Notes](studies/cross-intersecting-triple-matchings/writeup/main.md) |
| [Extended irregular domination on cycles of order divisible by four](studies/cycle-irregular-domination/README.md) | `proved` | `unverified-novel` | [Lorenzo Mella, Anita Pasotti, The extended irregular domination problem, Definition 1 on p. 718 and Conjecture 10 on p. 735 (preprint Conjecture 6.1)](https://doi.org/10.22049/cco.2024.30046.2289) | chatgpt | [Lean](studies/cycle-irregular-domination/lean/Result.lean) · [Audit](studies/cycle-irregular-domination/verification/audit.txt) · [Notes](studies/cycle-irregular-domination/writeup/main.md) |
| [Reversal and gamma positivity for generalized Eulerian triangles](studies/eulerian-triangle-reversal/README.md) | `proved` | `unverified-novel` | [Paul Barry, General Eulerian Polynomials as Moments Using Exponential Riordan Arrays, conjecture at the end of Example 18, p. 11, using Theorem 14 on p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry4/barry271.pdf#page=11) | chatgpt | [Lean](studies/eulerian-triangle-reversal/lean/Journal.lean) · [Audit](studies/eulerian-triangle-reversal/verification/audit.txt) · [Notes](studies/eulerian-triangle-reversal/writeup/main.md) |
| [The smallest expected common subsequence length of i.i.d. permutations](studies/expected-lcs-permutations/README.md) | `disproved` | `unverified-novel` | [Boris Bukh, Lidong Zhou, Twins in words and long common subsequences in permutations, Conjecture 9, p. 4 of the author version arXiv:1307.0088](https://doi.org/10.1007/s11856-016-1323-8) | chatgpt | [Lean](studies/expected-lcs-permutations/lean/Average.lean) · [Audit](studies/expected-lcs-permutations/verification/audit.txt) · [Notes](studies/expected-lcs-permutations/writeup/main.md) |
| [Strict log-balancedness of the Fibonacci–Catalan convolution](studies/fibonacci-catalan-log-balance/README.md) | `proved` | `unverified-novel` | [K. Kowitz, F.-Z. Zhao, Conjecture 26, p. 20](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kowitz/kowitz7.pdf#page=20) | chatgpt | [Lean](studies/fibonacci-catalan-log-balance/lean/KowitzZhao.lean) · [Audit](studies/fibonacci-catalan-log-balance/verification/audit.txt) · [Notes](studies/fibonacci-catalan-log-balance/writeup/main.md) |
| [Hooks in a fixed column and marked parts of a partition](studies/fixed-column-hooks/README.md) | `proved` | `unverified-novel` | [Philip Cuthbertson, Fixed Hooks in Arbitrary Columns of Partitions, Conjecture 1, p. 13](https://math.colgate.edu/~integers/z28/z28.pdf#page=13) | chatgpt | [Lean](studies/fixed-column-hooks/lean/Conjecture.lean) · [Audit](studies/fixed-column-hooks/verification/audit.txt) · [Notes](studies/fixed-column-hooks/writeup/main.md) |
| [The repetition threshold for products of factors on four letters](studies/four-letter-factor-products/README.md) | `proved` | `unverified-novel` | [P. Fleischmann, P. Ochem et al., Unnumbered conjecture at the end of Section 3, p. 7 of the authors’ manuscript](https://www.lirmm.fr/~ochem/morphisms/ipieces.pdf#page=7) | chatgpt | [Lean](studies/four-letter-factor-products/lean/Products.lean) · [Audit](studies/four-letter-factor-products/verification/audit.txt) · [Notes](studies/four-letter-factor-products/writeup/main.md) |
| [Critical positions of remoteness eighteen in exact slow Nim](studies/four-move-slow-nim-remoteness/README.md) | `disproved-with-nuance` | `unverified-novel` | [V. Gurvich, D. Martynov et al., Conjecture 1, p. 18](https://math.colgate.edu/~integers/yg1/yg1.pdf#page=18) | chatgpt | [Lean](studies/four-move-slow-nim-remoteness/lean/Results.lean) · [Audit](studies/four-move-slow-nim-remoteness/verification/audit.txt) · [Notes](studies/four-move-slow-nim-remoteness/writeup/main.md) |
| [The exact minimum of a four-variable Jacobsthal–Tverberg sum](studies/four-variable-floor-sums/README.md) | `proved` | `unverified-novel` | [T. Thanatipanonda, E. Wong, Unnumbered lower-bound conjecture before Theorem 15, Section 4, p. 15](https://cs.uwaterloo.ca/journals/JIS/VOL21/Wong/wong7.pdf#page=15) | chatgpt | [Lean](studies/four-variable-floor-sums/lean/Four.lean) · [Audit](studies/four-variable-floor-sums/verification/audit.txt) · [Notes](studies/four-variable-floor-sums/writeup/main.md) |
| [Real roots and strict interlacing for generalized Lah polynomials](studies/generalized-lah-interlacing/README.md) | `proved` | `reproof` | [Aleks Žigon Tankosič, The (l, r)-Lah Numbers, Conjecture 10 on p. 14, equations (21) and (28) on pp. 8 and 13](https://cs.uwaterloo.ca/journals/JIS/VOL26/Tankosic/tank2.pdf#page=14) | chatgpt | [Lean](studies/generalized-lah-interlacing/lean/LahResult.lean) · [Audit](studies/generalized-lah-interlacing/verification/audit.txt) · [Notes](studies/generalized-lah-interlacing/writeup/main.md) |
| [Determinant and rank of Barry’s generalized Pascal kernel](studies/generalized-pascal-kernel/README.md) | `proved` | `unverified-novel` | [P. Barry, Conjecture 31, Section 6, p. 19](https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry2/barry231.pdf#page=19) | chatgpt | [Lean](studies/generalized-pascal-kernel/lean/Journal.lean) · [Audit](studies/generalized-pascal-kernel/verification/audit.txt) · [Notes](studies/generalized-pascal-kernel/writeup/main.md) |
| [Gap-vertex numbers of generalized Petersen graphs](studies/generalized-petersen-gap-labeling/README.md) | `proved` | `reproof` | [Sundarrajan R., Murugan V., Gap-vertex labellings of generalized Petersen graphs, Conjecture 4.1](https://doi.org/10.61091/ars168-08) | chatgpt | [Lean](studies/generalized-petersen-gap-labeling/lean/Answer.lean) · [Audit](studies/generalized-petersen-gap-labeling/verification/audit.txt) · [Notes](studies/generalized-petersen-gap-labeling/writeup/main.md) |
| [Greedy maximization of coefficients of nested partial sums](studies/greedy-nested-sum-coefficients/README.md) | `proved` | `unverified-novel` | [Sela Fried, On the Coefficients of the Distinct Monomials in the Expansion of x1(x1+x2) … (x1+…+xn), p. 2 and §3, Question 2 and Algorithm 1, pp. 11–12](https://cs.uwaterloo.ca/journals/JIS/VOL25/Fried/fried3.pdf#page=2) | chatgpt | [Lean](studies/greedy-nested-sum-coefficients/lean/Fried.lean) · [Audit](studies/greedy-nested-sum-coefficients/verification/audit.txt) · [Notes](studies/greedy-nested-sum-coefficients/writeup/main.md) |
| [Intermediate Circular Repetition Thresholds](studies/intermediate-circular-threshold/README.md) | `proved` | `unverified-novel` | [James D. Currie, Lucas Mol et al., Section 1, p. 3 (restated as Conjecture 1 in arXiv:1912.11388, p. 4)](https://doi.org/10.37236/7985) | gemini, chatgpt, claude | [Lean](studies/intermediate-circular-threshold/lean/Repetition.lean) · [Audit](studies/intermediate-circular-threshold/verification/audit.txt) · [Notes](studies/intermediate-circular-threshold/writeup/main.md) |
| [The complete graph maximizes every iterated line-graph Wiener ratio](studies/iterated-line-wiener-maximum/README.md) | `proved` | `unverified-novel` | [K. Hriňáková, M. Knor et al., Maximum assertion in the abstract and Conjecture 1.5](https://doi.org/10.26493/2590-9770.1257.dda) | chatgpt | [Lean](studies/iterated-line-wiener-maximum/lean/Literal.lean) · [Audit](studies/iterated-line-wiener-maximum/verification/audit.txt) · [Notes](studies/iterated-line-wiener-maximum/writeup/main.md) |
| [Greedy parasequences for rotations and quadratic bounds for coverage](studies/kimberling-rotation-parasequences/README.md) | `nuanced` | `unverified-novel` | [C. Kimberling, Example 22, p. 10, read alongside Definition 16, p. 8, and the algorithm on p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL25/Kimberling/kimber16.pdf#page=10) | chatgpt | [Lean](studies/kimberling-rotation-parasequences/lean/Kimberling.lean) · [Audit](studies/kimberling-rotation-parasequences/verification/audit.txt) · [Notes](studies/kimberling-rotation-parasequences/writeup/main.md) |
| [A power saving for nonintegral Lucas multinomial Catalan numbers](studies/lucas-multinomial-catalan-density/README.md) | `proved` | `unverified-novel` | [J. Cera da Conceição, Conjecture 28, p. 25](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf#page=25) | chatgpt | [Lean](studies/lucas-multinomial-catalan-density/lean/CeraResult.lean) · [Audit](studies/lucas-multinomial-catalan-density/verification/audit.txt) · [Notes](studies/lucas-multinomial-catalan-density/writeup/main.md) |
| [Minimum lengths of crucial abelian power-free words](studies/minimum-crucial-abelian-words/README.md) | `proved` | `unverified-novel` | [A. Glen, B. V. Halldórsson et al., Conjecture 1, p. 94](https://dmtcs.episciences.org/articles/513/download#page=12) | chatgpt | [Lean](studies/minimum-crucial-abelian-words/lean/Minimum.lean) · [Audit](studies/minimum-crucial-abelian-words/verification/audit.txt) · [Notes](studies/minimum-crucial-abelian-words/writeup/main.md) |
| [Greedy termination and a linear bound for squarefree extensions](studies/nonchalant-squarefree-termination/README.md) | `nuanced` | `unverified-novel` | [J. Grytczuk, H. Kordulewski et al., Conjecture 11, p. 9, and the related Conjecture 10, p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=9) | chatgpt | [Lean](studies/nonchalant-squarefree-termination/lean/Nonchalant.lean) · [Audit](studies/nonchalant-squarefree-termination/verification/audit.txt) · [Notes](studies/nonchalant-squarefree-termination/writeup/main.md) |
| [Induced paths of odd order and optimal cycle blow-ups](studies/odd-path-edge-inducibility/README.md) | `disproved` | `unverified-novel` | [Y. Wang, X. Zhao et al., Conjecture 10, p. 4, numbered 1.10 in the preprint](https://doi.org/10.37236/14422) | chatgpt | [Lean](studies/odd-path-edge-inducibility/lean/Refutation.lean) · [Audit](studies/odd-path-edge-inducibility/verification/audit.txt) · [Notes](studies/odd-path-edge-inducibility/writeup/main.md) |
| [Height-fourteen counterexamples in Pyramid Nim](studies/pyramid-nim-height-fourteen/README.md) | `disproved` | `unverified-novel` | [Stephen J. Curran, Daniel Gray et al., Pyramid Nim, Conjecture 1 on p. 12 and Conjecture 3 on p. 13](https://math.colgate.edu/~integers/wg2/wg2.pdf#page=12) | chatgpt | [Lean](studies/pyramid-nim-height-fourteen/lean/Result.lean) · [Audit](studies/pyramid-nim-height-fourteen/verification/audit.txt) · [Notes](studies/pyramid-nim-height-fourteen/writeup/main.md) |
| [A sharp counterexample on rare letters in crucial words for abelian powers](studies/rare-letters-crucial-words/README.md) | `disproved` | `unverified-novel` | [S. Avgustinovich, A. Glen et al., Conjecture 2, Section 3, p. 607](https://bioinformatics.ru.is/papers/DAM_CrucialWords.pdf#page=4) | chatgpt | [Lean](studies/rare-letters-crucial-words/lean/Crucial.lean) · [Audit](studies/rare-letters-crucial-words/verification/audit.txt) · [Notes](studies/rare-letters-crucial-words/writeup/main.md) |
| [Partial sums in restricted partition polynomials](studies/restricted-partition-partial-sums/README.md) | `disproved-with-nuance` | `unverified-novel` | [Karl Dilcher, Larry Ericksen, Polynomial Analogues of Restricted b-ary Partition Functions, pp. 19–20, conjecture before Example 24, equations (66) and (70)](https://cs.uwaterloo.ca/journals/JIS/VOL22/Dilcher/dilcher44.pdf#page=20) | chatgpt | [Lean](studies/restricted-partition-partial-sums/lean/Journal.lean) · [Audit](studies/restricted-partition-partial-sums/verification/audit.txt) · [Notes](studies/restricted-partition-partial-sums/writeup/main.md) |
| [Counting self-complementary tournament score sequences](studies/self-complementary-tournament-scores/README.md) | `proved` | `unverified-novel` | [P. K. Stockmeyer, Joint conjecture at the end of Section 6, p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL26/Stockmeyer/stock14.pdf#page=8) | chatgpt | [Lean](studies/self-complementary-tournament-scores/lean/Literal.lean) · [Audit](studies/self-complementary-tournament-scores/verification/audit.txt) · [Notes](studies/self-complementary-tournament-scores/writeup/main.md) |
| [The repetition spectrum of the Thue–Morse word in base 3/2](studies/sesquinary-critical-exponent/README.md) | `proved` | `unverified-novel` | [F. M. Dekking, Conjecture 10 (attributed to Jeffrey Shallit), p. 4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Dekking/dek25.pdf#page=4) | chatgpt | [Lean](studies/sesquinary-critical-exponent/lean/Critical.lean) · [Audit](studies/sesquinary-critical-exponent/verification/audit.txt) · [Notes](studies/sesquinary-critical-exponent/writeup/main.md) |
| [Uniform factor frequencies of the Thue–Morse word in base 3/2](studies/sesquinary-factor-frequencies/README.md) | `proved` | `unverified-novel` | [F. M. Dekking, Conjectures 7–9, pp. 3–4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Dekking/dek25.pdf#page=3) | chatgpt | [Lean](studies/sesquinary-factor-frequencies/lean/Conjectures.lean) · [Audit](studies/sesquinary-factor-frequencies/verification/audit.txt) · [Notes](studies/sesquinary-factor-frequencies/writeup/main.md) |
| [Prime clusters and simultaneous divisibility of binomial coefficients](studies/shifted-fuss-catalan-divisibility/README.md) | `proved` | `unverified-novel` | [C. Ballot, Unnumbered conjecture immediately before Theorem 16, p. 15](https://cs.uwaterloo.ca/journals/JIS/VOL21/Ballot/ballot30.pdf#page=15) | chatgpt | [Lean](studies/shifted-fuss-catalan-divisibility/lean/BallotResult.lean) · [Audit](studies/shifted-fuss-catalan-divisibility/verification/audit.txt) · [Notes](studies/shifted-fuss-catalan-divisibility/writeup/main.md) |
| [Limit repetitions of shortest period in Dejean words](studies/shortest-limit-repetitions/README.md) | `proved` | `unverified-novel` | [G. Badkobeh, M. Crochemore et al., Conjecture 5.4, p. 429](https://www.numdam.org/item/ITA_2014__48_4_419_0.pdf#page=11) | chatgpt | [Lean](studies/shortest-limit-repetitions/lean/Limit.lean) · [Audit](studies/shortest-limit-repetitions/verification/audit.txt) · [Notes](studies/shortest-limit-repetitions/writeup/main.md) |
| [Repeated blocks in square-root continued fractions](studies/square-root-period-blocks/README.md) | `disproved-with-nuance` | `unverified-novel` | [A. S. Nimbran, P. Levrie, Patterns in Continued Fractions of Square Roots, conjecture following Theorem 5 on p. 12, with the family convention on p. 3](https://cs.uwaterloo.ca/journals/JIS/VOL26/Nimbran/nimbran14.pdf#page=12) | chatgpt | [Lean](studies/square-root-period-blocks/lean/Strings.lean) · [Audit](studies/square-root-period-blocks/verification/audit.txt) · [Notes](studies/square-root-period-blocks/writeup/main.md) |
| [Strict concavity of successive ratios for Sun polynomials](studies/sun-ratio-concavity/README.md) | `proved` | `unverified-novel` | [Brian Yi Sun, Conjecture 4.7, p. 9](https://doi.org/10.1186/s13660-018-1614-1) | chatgpt | [Lean](studies/sun-ratio-concavity/lean/Journal.lean) · [Audit](studies/sun-ratio-concavity/verification/audit.txt) · [Notes](studies/sun-ratio-concavity/writeup/main.md) |
| [Arbitrarily long S-crucial square-free permutations](studies/supercrucial-square-free-permutations/README.md) | `proved` | `unverified-novel` | [I. Gent, S. Kitaev et al., Conjecture 10, Section 4, p. 16](https://cs.uwaterloo.ca/journals/JIS/VOL18/Kitaev/kitaev10.pdf#page=16) | chatgpt | [Lean](studies/supercrucial-square-free-permutations/lean/Super.lean) · [Audit](studies/supercrucial-square-free-permutations/verification/audit.txt) · [Notes](studies/supercrucial-square-free-permutations/writeup/main.md) |
| [A lower bound for the generalized repetition threshold of ternary words](studies/ternary-generalized-threshold/README.md) | `disproved` | `unverified-novel` | [L. Ilie, P. Ochem et al., Conjecture 2, p. 7 of the authors’ manuscript](https://www.lirmm.fr/~ochem/morphisms/IOS-TCS.pdf#page=7) | chatgpt | [Lean](studies/ternary-generalized-threshold/lean/Ternary.lean) · [Audit](studies/ternary-generalized-threshold/verification/audit.txt) · [Notes](studies/ternary-generalized-threshold/writeup/main.md) |
| [Linear deletion distance to shuffle squares in ternary words](studies/ternary-shuffle-square-distance/README.md) | `disproved` | `unverified-novel` | [Ayush Basu, Andrzej Ruciński, How far are ternary words from shuffle squares?, §4.3, Problem 4.1, first question on p. 8](https://doi.org/10.26493/1855-3974.3211.86d) | chatgpt | [Lean](studies/ternary-shuffle-square-distance/lean/Twins.lean) · [Audit](studies/ternary-shuffle-square-distance/verification/audit.txt) · [Notes](studies/ternary-shuffle-square-distance/writeup/main.md) |
| [Maximum total sigma irregularity in triangle-free graphs](studies/triangle-free-sigma-irregularity/README.md) | `proved` | `unverified-novel` | [S. Filipovski, D. Dimitrov et al., Conjecture 6.1, p. 11](https://amc-journal.eu/index.php/amc/article/download/3268/2206#page=11) | chatgpt | [Lean](studies/triangle-free-sigma-irregularity/lean/Literal.lean) · [Audit](studies/triangle-free-sigma-irregularity/verification/audit.txt) · [Notes](studies/triangle-free-sigma-irregularity/writeup/main.md) |
| [The second triplet Sombor value and a prescribed vertex degree](studies/triplet-sombor-spiders/README.md) | `proved` | `unverified-novel` | [X. Ding, X. Zuo et al., Conjecture 3, p. 476](https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_457-476.pdf#page=20) | chatgpt | [Lean](studies/triplet-sombor-spiders/lean/Answer.lean) · [Audit](studies/triplet-sombor-spiders/verification/audit.txt) · [Notes](studies/triplet-sombor-spiders/writeup/main.md) |
| [Undirected repetition thresholds for all alphabets of size at least four](studies/undirected-repetition-threshold/README.md) | `proved` | `unverified-novel` | [J. D. Currie, L. Mol, Conjecture 1, p. 3 of the author version](https://arxiv.org/pdf/2006.07474#page=3) | chatgpt | [Lean](studies/undirected-repetition-threshold/lean/Threshold.lean) · [Audit](studies/undirected-repetition-threshold/verification/audit.txt) · [Notes](studies/undirected-repetition-threshold/writeup/main.md) |
| [Column order and finite differences of water capacity](studies/water-capacity-columns/README.md) | `proved` | `unverified-novel` | [Aubrey Blecher, Arnold Knopfmacher, Water capacity of random functions, conjecture after Corollary 4.1, p. 86](https://doi.org/10.47443/cm.2025.097) | chatgpt | [Lean](studies/water-capacity-columns/lean/Columns.lean) · [Audit](studies/water-capacity-columns/verification/audit.txt) · [Notes](studies/water-capacity-columns/writeup/main.md) |
| [Hankel determinants of weighted Catalan transforms](studies/weighted-catalan-hankel/README.md) | `proved` | `unverified-novel` | [Ö. Deveci, A. G. Shannon, Conjecture 3, p. 10, using the finite sum on p. 6 and the matrix on p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL25/Deveci/deveci5.pdf#page=10) | chatgpt | [Lean](studies/weighted-catalan-hankel/lean/Journal.lean) · [Audit](studies/weighted-catalan-hankel/verification/audit.txt) · [Notes](studies/weighted-catalan-hankel/writeup/main.md) |
| [Step counts in zigzag knight bridges](studies/zigzag-knight-bridges/README.md) | `proved` | `unverified-novel` | [J.-L. Baril, N. Hassler et al., Conjecture 3.1, p. 11](https://ecajournal.haifa.ac.il/Volume2025/ECA2025_S2A6.pdf#page=11) | chatgpt | [Lean](studies/zigzag-knight-bridges/lean/Conjecture.lean) · [Audit](studies/zigzag-knight-bridges/verification/audit.txt) · [Notes](studies/zigzag-knight-bridges/writeup/main.md) |
<!-- CATALOG:END -->
