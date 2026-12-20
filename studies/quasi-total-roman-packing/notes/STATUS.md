# Source and scope

A. Cabrera Martínez, J. C. Hernández-Gómez, J. M. Sigarreta. Mathematics 9 (2021), 2823. [On the Quasi-Total Roman Domination Number of Graphs, final conjecture in §3 on p. 10](https://mdpi-res.com/d_attachment/mathematics/mathematics-09-02823/article_deploy/mathematics-09-02823.pdf#page=10). [DOI 10.3390/math9212823](https://doi.org/10.3390/math9212823).

## Formal claim

The main theorem assumes a finite simple graph without isolated vertices and a packing with pairwise disjoint closed neighborhoods. The printed definition instead requires pairwise intersections. Under that reading the claimed inequality fails by an unbounded margin even on connected trees.

See `Roman.standard`, `Roman.covers`, `Roman.tight`, `Roman.literalFailure`, `Roman.unbounded` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Compared the printed condition with Theorem 1 and Lemma 2 and searched for the packing conjecture and results on coronas. Theorem 12 imposes extra graph hypotheses. No prior resolution for all isolate-free graphs was found in the sources checked.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
