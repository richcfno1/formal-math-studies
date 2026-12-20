# Source and scope

T.-M. Wang. Mathematics 13 (2025), 3969. [On Vertex Magic 3-Regular Graphs with a Perfect Matching, Conjectures 1 and 2 on p. 10](https://mdpi-res.com/d_attachment/mathematics/mathematics-13-03969/article_deploy/mathematics-13-03969.pdf#page=10). [DOI 10.3390/math13243969](https://doi.org/10.3390/math13243969).

## Formal claim

The common vertex weight is 17t(n/4) + 2. The classification under both conventions concerns only copies of K₄. Larger single components and orders congruent to two modulo four are outside the result.

See `Magic.Harary.resolved`, `Magic.Harary.allOdd`, `Magic.solution`, `Magic.classification` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Compared Wang's conjectures with Gómez and Kovář, Ars Combinatoria 113 (2014), Figure 9 and Conjecture 1. Their three-copy labels inform the insertion construction. Searches for Harary graph unions and vertex-magic total labelings found no earlier full solution among the sources checked.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
