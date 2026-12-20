# Source and scope

Roslan Hasni, Fateme Movahedi, Hailiza Kamarulhaili, Mohammad Hadi Akhbari. Ars Combinatoria 159 (2024), 179–186. [Sharp Upper Bound for Harmonic Index of Trees with Given Total Domination Number, Conjecture 1 and (3) on p. 185](https://combinatorialpress.com/article/ars/sharp-upper-bound-for-harmonic-index-of-trees-with-given-total-domination-number.pdf#page=7). [DOI 10.61091/ars159-15](https://doi.org/10.61091/ars159-15).

## Formal claim

For every finite simple tree of order n ≥ 2 the replacement is 12H ≥ 7γₜ + 10 − 24/n. The formal sharpness result quantifies over rational corrections. The original equality cases and the extra restriction to odd total domination number are outside the result.

See `Harmonic.counterexample`, `Harmonic.sharp`, `Harmonic.uniform`, `Harmonic.corrected`, `Harmonic.Star.exactGap`, `Harmonic.Broom.counter` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the lower-bound conjecture separately from the preceding upper-bound comparison. Searches for harmonic index, total domination and counterexamples on trees found no earlier resolution in the consulted records.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
