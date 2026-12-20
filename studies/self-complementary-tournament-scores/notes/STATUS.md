# Source and scope

P. K. Stockmeyer. Journal of Integer Sequences 26 (2023), Article 23.5.2. [Joint conjecture at the end of Section 6, p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL26/Stockmeyer/stock14.pdf#page=8).

## Formal claim

Each sorted list of scores counts once. Self-complementarity means that opposite entries sum to n−1, with no isomorphism requirement on the realizing tournament. The bounds give the order of growth without an asymptotic leading constant.

See `Score.literal`, `Score.stockmeyer`, `Score.explicit` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Searched for Stockmeyer and self-complementary tournament score sequences and reviewed the recorded checks of OEIS A345470 and A351869. Known counts for unrestricted tournaments and related undirected degree-sequence estimates leave the joint claim distinct. No earlier solution appeared in these results.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
