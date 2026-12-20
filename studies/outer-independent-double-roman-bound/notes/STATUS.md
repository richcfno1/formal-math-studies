# Source and scope

S. Nazari-Moghaddam, M. Chellali, S. M. Sheikholeslami. Ars Combinatoria 162 (2025), 51–70. [Outer Independent Double Roman Domination in Unicyclic and Bicyclic Graphs, Conjecture 3.3 on p. 70](https://combinatorialpress.com/article/ars/Volume%20162/outer-independent-double-roman-domination-in-unicyclic-and-bicyclic-graphs.pdf#page=20). [DOI 10.61091/ars162-05](https://doi.org/10.61091/ars162-05).

## Formal claim

The literal connected cactus formulation fails for K₁ and K₂ alone. For each positive cycle count k the study constructs a connected cactus with 6k vertices and domination weight 8k attaining equality. There is no classification of all equality graphs.

See `Roman.cactusResult`, `Roman.literal`, `Roman.classification`, `Roman.allConnected`, `Roman.allCycles`, `Roman.Family.sharp` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the cactus definition and the order hypothesis in the earlier tree bound against the conjecture. Searches for outer-independent double Roman domination and cactus bounds found no previous general solution among the records consulted.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
