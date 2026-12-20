# Source and scope

P. Fleischmann, P. Ochem, K. Reshadi. Theoretical Computer Science 791 (2019), 123–126. [Unnumbered conjecture at the end of Section 3, p. 7 of the authors’ manuscript](https://www.lirmm.fr/~ochem/morphisms/ipieces.pdf#page=7). [DOI 10.1016/j.tcs.2019.04.013](https://doi.org/10.1016/j.tcs.2019.04.013).

## Formal claim

The factors may overlap, repeat or be reordered. Every interval in each concatenation is tested. A finite obstruction for two factors supplies the lower bound for all i.

See `Products.journal`, `Products.simultaneous` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Compared the author manuscript with arXiv:1809.01426 and journal metadata. The typeset text was unavailable for comparison. The two-factor lower bound goes back to Mousavi and Shallit. Searching the authors, factor products and the four-letter threshold revealed no earlier matching general upper bound.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
