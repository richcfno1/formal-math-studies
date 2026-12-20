# Source and scope

L. Mol, N. Rampersad, J. Shallit. Electronic Journal of Combinatorics 27(4) (2020), P4.42. [Conjecture 26, p. 13, including the binary specialization in Conjecture 5, p. 3](https://doi.org/10.37236/9703).

## Formal claim

Ordinary and strict thresholds are both allowed. The extension count distinguishes output words, so multiple insertions producing the same output count once. The uniform cutoff need not be optimal.

See `Powers.prove26`, `Powers.prove5`, `Powers.cutoff`, `Powers.many_extensions`, `Powers.failed_bound` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the journal and arXiv:2006.10152 references and searched the authors, extremal beta-free words and Conjecture 26. Results on fixed square avoidance or prescribed sparse insertions use different threshold hypotheses. No prior proof of the uniform upper-threshold assertion was found.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
