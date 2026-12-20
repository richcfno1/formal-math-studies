# Source and scope

Boris Alexeev, Paul Ellis, Michael Richter, Thotsaporn Aek Thanatipanonda. INTEGERS 25 (2025), G1. [The Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games, Conjecture 3 on p. 12](https://math.colgate.edu/~integers/zg1/zg1.pdf#page=12). [DOI 10.5281/zenodo.15283760](https://doi.org/10.5281/zenodo.15283760).

## Formal claim

A penult must admit a move and every move must give the opponent an immediate win. The minimum is attained for every n ≥ 2. No penult exists on the unit board, where the natural-number empty infimum is zero.

See `Penults.conjecture3`, `Penults.density`, `Penults.sharpened`, `Penults.no_unit_penult` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the definitions and conjecture and searched for the minimum penult density in Impartial Tak. The published upper bound addresses one direction. No earlier proof of the matching lower bound surfaced in the search.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
