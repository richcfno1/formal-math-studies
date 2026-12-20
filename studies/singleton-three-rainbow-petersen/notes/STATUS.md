# Source and scope

R. Erveš, J. Žerovnik. Symmetry 13 (2021), 1860. [On 3-Rainbow Domination Number of Generalized Petersen Graphs P(6k,k), Conjecture 1 on p. 10](https://mdpi-res.com/d_attachment/symmetry/symmetry-13-01860/article_deploy/symmetry-13-01860.pdf#page=10). [DOI 10.3390/sym13101860](https://doi.org/10.3390/sym13101860).

## Formal claim

Vertices can carry only an empty set or a single color, and the inner step is k as written in the conjecture. For k = 3 the resulting interval is [21,22]. The exact value in that case is left open.

See `Singleton.solution`, `Singleton.cluster`, `Singleton.eighteen`, `Singleton.lower`, `Singleton.upper` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the named graph against the conjecture and searched for singleton three-rainbow bounds on P(6k,k). Theorem 2 of Symmetry 14 (2022), 2086 gives a strict lower bound above 6k in this class. No earlier proof of the entire interval surfaced in these searches.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
