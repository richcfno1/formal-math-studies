# Source and scope

Y. Wang, X. Zhao, M. Lu. Electronic Journal of Combinatorics 33(2) (2026), P2.17. [Conjecture 10, p. 4, numbered 1.10 in the preprint](https://doi.org/10.37236/14422).

## Formal claim

Copies count vertex sets. For k = 2r−1 and 2rt edges, alternating part sizes t and 1 yield r(t+1)t^(r−1) induced paths. The k = 5 and 7 cases and the true optimum for arbitrary graphs are left open.

See `OddPaths.counterexample`, `OddPaths.fails`, `OddPaths.alternating_best`, `OddPaths.alternating_only` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Searched for edge inducibility, odd paths, Wang, Zhao and Lu and reviewed the paper’s comparison with arXiv:2509.24064. That counterexample concerns the even-order conjecture. No resolution of the odd-order assertion was found in the indexed results.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
