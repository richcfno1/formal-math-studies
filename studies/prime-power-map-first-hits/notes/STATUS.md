# Source and scope

Steven, Jonathan Hoseana. Journal of Integer Sequences 24 (2021), 21.2.2. [The Prime-Power Map, Conjecture 19 on p. 19](https://cs.uwaterloo.ca/journals/JIS/VOL24/Hoseana/hoseana4.pdf#page=19).

## Formal claim

The initial state counts as the first term of the orbit. Both negative-power decay and convergence to zero fail. The bounds do not assert existence of the individual frequency limits or determine a limiting ratio of mean times.

See `PrimeMap.refuted`, `PrimeMap.not_sparse`, `PrimeMap.half_sharp`, `PrimeMap.frequency_lower`, `PrimeMap.density_upper`, `PrimeMap.mean_bound` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the orbit and density definitions against Conjecture 19 and searched for first hits, attractors and prime-power-map densities. The preprint and A336825 are related records. No prior disproof or equivalent density theorem was found in the consulted material.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
