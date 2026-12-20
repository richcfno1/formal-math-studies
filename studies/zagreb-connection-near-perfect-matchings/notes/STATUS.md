# Source and scope

Xia Wang, Lingping Zhong, Guoqing Ding. Ars Combinatoria 164 (2025), 117–131. [On Maximum Zagreb Connection Indices for Trees with Fixed Matching Number, Conjecture 3.1(1)–(2) on p. 128 and Figure 10](https://combinatorialpress.com/article/ars/volume%20164/on-maximum-zagreb-connection-indices-for-trees-with-fixed-matching-number.pdf#page=12). [DOI 10.61091/ars164-07](https://doi.org/10.61091/ars164-07).

## Formal claim

Only the explicitly numbered cases n − 2m = 1 and 2 are proved here. The general three-candidate assertion had already been disproved for n − 2m = 5. The examples (10,4) and (12,5) were already reported in the original article.

See `Zagreb.first`, `Zagreb.second`, `Zagreb.classification`, `Zagreb.rigid` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the two special orders against the paper's examples and the public counterexample at (17,6). Searches under second Zagreb connection index, second leap Zagreb index and fixed matching number found no earlier complete proof for these two orders among the sources checked.

- [LuminaBench, Counterexample to the general Zagreb tree conjecture, 2 December 2026](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/zagreb-tree) The counterexample has n = 17 and m = 6. It leaves both special-order statements considered here undecided.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
