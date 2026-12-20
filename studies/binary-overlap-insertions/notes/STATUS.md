# Source and scope

J. Grytczuk, H. Kordulewski, B. Pawlik. Journal of Integer Sequences 24 (2021), Article 21.8.7. [Squarefree Extensions of Words, Question 14 on p. 11 and the recursion in §2.1 on p. 3](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=11).

## Formal claim

The published priority minimizes suffix length before choosing the smaller letter. The wider rule requires choosing zero at either endpoint if both letters work there. Initial lengths of at least 28 give an upper bound of 64 moves.

See `Overlap.exact_standard`, `Overlap.question14_negative`, `Overlap.steps_le`, `Overlap.large_steps_le` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Checked the archived prior-art record and searched for nonchalant binary overlap-free extensions and Question 14. Extremality of the terminal word was known. No earlier general bound for this insertion rule was found. The catalog had no matching study. The search cannot establish priority.

- [L. Mol, N. Rampersad and J. Shallit, Extremal overlap-free and extremal β-free binary words, EJC 27 (2020), P4.42](https://doi.org/10.37236/9703) Prior extremality of the terminal word. The contribution here includes the general termination bound.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
