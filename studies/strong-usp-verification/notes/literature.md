# Source and literature check

Search cutoff 2026-12-20. The question concerns recognition of an explicitly listed strong uniquely solvable puzzle with both dimensions variable. No earlier resolution of this question was found in the material checked. The novelty status remains `unverified-novel`. A mechanical proof of the Lean statement cannot establish priority.

## Source trail

- [Simons Institute slides, 2017, slide 25](https://simons.berkeley.edu/sites/default/files/docs/8993/talk-3.pdf#page=25) give the name SUSP-Check, the permutation criterion and the upper bound.
- [Anderson, Ji and Xu, SAT 2020](https://doi.org/10.1007/978-3-030-51825-7_32), §3.2, p. 470, raise the unnumbered question after Lemma 3. In the expanded version, [p. 8](https://arxiv.org/pdf/2301.00074#page=8) identifies the restriction on the hypergraphs and [§8, p. 30](https://arxiv.org/pdf/2301.00074#page=30) asks “Is strong-USP verification coNP-complete?”
- [Anderson and Le, COCOON 2023](https://doi.org/10.1007/978-3-031-49193-1_4) give a polynomial-time test for the simplifiable subclass. Their preprint still identifies general verification as open on [p. 2](https://arxiv.org/pdf/2307.06463#page=2) and in [§6, p. 18](https://arxiv.org/pdf/2307.06463#page=18). The study follows [Definitions 1 and 2, p. 4](https://arxiv.org/pdf/2307.06463#page=4), using zero-based symbols.
- The [SC26 student research presentation](https://sc26.conference-program.com/presentation/?id=src_post125&sess=sess329) reports further progress in searching for simplifiable puzzles. The question here is the complexity of testing one arbitrary table.

## Search scope and limitations

The repository check covered existing study metadata and pull requests. Searches combined “strong USP”, “SUSP-Check”, “strong uniquely solvable puzzle”, “verification”, “coNP-complete”, “coNP-hard”, “three-dimensional matching”, “another solution” and “matrix multiplication”. Sources included arXiv, zbMATH Open, web indexes, GitHub, OEIS, the Google DeepMind formal-conjectures repository and the Erdős Problems community database. Citation checks included OpenAlex records [W3040032860](https://openalex.org/W3040032860) and [W4389482233](https://openalex.org/W4389482233), Crossref and Semantic Scholar.

Direct Google Scholar and MathSciNet queries were rate-limited or denied. Some original repository material and thesis full texts could not be inspected. Search coverage is incomplete, especially for unpublished work and equivalent statements under different names.

[Earlier work on matrix multiplication](https://arxiv.org/abs/math/0511460) motivates strong puzzles. Extremal capacity, testing a restricted subclass and finding an alternative matching in an arbitrary hypergraph are distinct questions. The key issue here is realizing enough hypergraphs through the same collection of ternary row words in all three coordinates. The [write-up](../writeup/main.md) separates that construction from the known matching characterization and the existing NP-completeness result used as the reduction source.
