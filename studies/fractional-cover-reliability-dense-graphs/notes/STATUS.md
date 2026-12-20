# Source and scope

David Brown, Caitlynn Clawson, Aysel Erey, Rudy Garcia, Carter Green, Derek Hein, Samuel Powell. Journal of Combinatorial Mathematics and Combinatorial Computing 122 (2024), 157–172. [Fractional Vertex Cover Reliability of Graphs, Conjecture 2 on p. 171](https://combinatorialpress.com/article/jcmcc/Volume%20122/fractional-vertex-cover-reliability-of-graphs.pdf#page=15). [DOI 10.61091/jcmcc122-13](https://doi.org/10.61091/jcmcc122-13).

## Formal claim

The graph order and size are fixed and all probabilities in the two tests are strictly positive. With three missing edges each test has a unique optimum up to isomorphism. The argument makes no general classification for other densities.

See `FRel.refute`, `FRel.impossible`, `FRel.lexLoses`, `FRel.alternatives`, `FRel.Five.counter` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the parameter domain and the proposed lexicographic optimizer. Searches for fractional vertex cover reliability, uniform optimality and the authors found the original paper but no earlier refutation among the records examined.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
