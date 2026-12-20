# Source and priority check

The search covered material available through 2026-12-20. The status is `unverified-novel`. No earlier proof or refutation of the precise injection question was found in the sources checked. This is a bounded literature search and cannot establish priority.

## Pinning down the question

The source is an unnumbered question in the online Polymath 11 discussion. The named section in [Timothy Gowers, FUNC4, 22 February 2016](https://gowers.wordpress.com/2016/02/22/func4-further-variants/) is “A weakening of Gil’s conjecture”. Its operative wording is

> an injection from $\mathcal A_{\overline x}$ to $\mathcal A_x$ that increases the size of each set.

The surrounding discussion fixes the interpretation.

- [Gil Kalai's first comment](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154506) uses “bijection”. [Gowers's reply](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154515) states the size-increasing injection condition, simplifies Hall's criterion and asks separately about reversing the quantifiers. Kalai gives [the cumulative inequalities](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154548), [the complementary formulation](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154567) and [the name injection-to-larger](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154616). Our counterexample excludes even an injection, so also excludes a bijection.
- The point must work for all thresholds simultaneously. This is consistent with [Kalai's clarification](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154637). The complement formulation makes strictness explicit by comparing sizes through $k$ to sizes through $k-1$.
- [Alec Edgington](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154627) and [Tobias Fritz](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154651) discussed the relation with weights. Uwe Stroinski reported [cyclic experiments](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154748) and [a special case](https://gowers.wordpress.com/2016/02/22/func4-further-variants/#comment-154860).
- The [archived Polymath wiki, section 5.1.2](https://web.archive.org/web/20250904012400id_/https://www.michaelnielsen.org/polymath/index.php?title=Frankl%27s_union-closed_conjecture#Injection-to-larger) distinguishes the size and superset questions. The 2025 snapshot preserves a page last edited in 2016.

## Why the five-point example does not settle this question

[Edgington's earlier counterexample](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154441) rules out requiring the image to contain the input. Take the empty set, the full set and all cyclic intervals of lengths two through four on five points. At every point the counts are as follows.

| Threshold $r$ | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Omitting the point, size at least $r$ | 7 | 6 | 6 | 3 | 1 | 0 |
| Containing the point, size at least $r+1$ | 10 | 10 | 8 | 5 | 1 | 0 |

Each target count is at least the corresponding input count. This suffices for a size-increasing injection. Process the inputs in descending order of size. At each step all previously used targets still qualify, and the inequality at the current input size guarantees an unused target. The [auxiliary check](../scripts/check.py) reproduces the table. The new construction uses only the necessary direction of this criterion.

## Search coverage and limitations

- Scanned all 128 existing study metadata files, the [live catalog](https://richcfno1.github.io/formal-math-studies/catalog.json) and related GitHub issues and PRs. No duplicate was identified.
- Inspected [Polymath 11](https://gowers.wordpress.com/category/polymath11/) posts and comments, Kalai's later discussions, arXiv, MathOverflow, zbMATH Open, Zenodo, OEIS, Erdős Problems, GitHub and web search results. Search terms included injection-to-larger, size-increasing injection, Kalai, Frankl, union-closed, majorization and stochastic dominance.
- Checked related formalizations including [DeepMind's UnionClosed.lean](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/Wikipedia/UnionClosed.lean) and [Schlesinger's Frankl project](https://github.com/SamuelSchlesinger/open-conjecture-formalizations/tree/0bec51dc01aa0ea91f22313803fabe02344cbbd9/combinatorics/frankl). Also checked [Hanson's review of experiments](https://ericphanson.com/blog/2026/playing-with-frankls-conjecture-using-llm-agents/) citing FUNC4.
- [Wang's weighted result](https://arxiv.org/abs/2609.25101) concerns a different condition on weights. [MathOverflow 490051](https://mathoverflow.net/questions/490051) discusses a comparison of sums. Neither supplies the size-threshold obstruction for every point required here.
- Direct requests to Google Scholar and MathSciNet returned HTTP 429 and 403, respectively. OpenAlex rate-limited the request. Those databases were not counted as successful searches. Unindexed work or a reformulation using different terminology could have been missed.
