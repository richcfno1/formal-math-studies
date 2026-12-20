# Source and scope

Xin Lu Tan, Mark Daniel Ward. INTEGERS 14 (2014), G06. [On Kotzig’s Nim, Conjecture 4.18 on p. 25](https://math.colgate.edu/~integers/og6/og6.pdf#page=25).

## Formal claim

The clockwise moves 3 and m on m + 1 vertices represent +3 and −1. The result applies to normal play from a marked zero. At m = 6 both openings have value two, an exception in the value formula that leaves the win-loss rule unchanged.

See `Backward.conjecture418`, `Backward.openings`, `Backward.all_positions`, `Backward.arbitrary_board`, `Backward.several` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the conjecture and Remark 4.19 for odd m. Liang's arXiv:2608.13273 studies fixed positive clockwise steps and a related local consistency method. Searches for the varying clockwise distance m found no full solution among accessible sources. Some full texts and citation lists were unavailable.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
