# Source and scope

A. Glen, B. V. Halldórsson, S. Kitaev. Discrete Mathematics & Theoretical Computer Science 12(5) (2010), 83–96. [Conjecture 1, p. 94](https://dmtcs.episciences.org/articles/513/download#page=12). [DOI 10.46298/dmtcs.513](https://doi.org/10.46298/dmtcs.513).

## Formal claim

The word uses all n letters, avoids the power internally and creates one after every single-letter right extension. The sufficient alphabet-size threshold need not be optimal. This is the minimum-length question, distinct from the rare-letter conjecture.

See `Minimum.glen_halldorsson_kitaev`, `Minimum.explicit_minimum`, `Minimum.lower_bound`, `Minimum.construction` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

The source gives the upper bound in Theorem 11. Avgustinovich et al. (DOI 10.1016/j.dam.2009.11.010) restate the same conjecture and prove a weaker lower bound. Searches for the title, authors and minimal lengths located no earlier full proof. The prior ProbXiv check covered only its web index.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
