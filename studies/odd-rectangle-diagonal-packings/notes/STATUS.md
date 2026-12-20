# Source and scope

P. Boyland, I. Roth, G. Pintér, I. Laukó, J. E. Schoenfield, S. Wasielewski. Journal of Integer Sequences 20 (2017), Article 17.2.4. [On the Maximum Number of Non-intersecting Diagonals in an Array, conjecture on p. 14, Proposition 13 on p. 15 and Question 1 on p. 23](https://cs.uwaterloo.ca/journals/JIS/VOL20/Pinter/pinter3.pdf#page=14).

## Formal claim

Segments are closed, so touching at endpoints is forbidden. Both side orders and width one are included. The three-dimensional problem remains outside the result.

See `OddGrids.allOdd`, `OddGrids.conjecture`, `OddGrids.optimum` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the archived references and searched for odd rectangular diagonal packings. Song treats odd squares and Fisher–Fitzpatrick address a related rectangular path bound. No previous complete treatment of odd rectangles was identified. The catalog had no matching study. The search cannot establish priority.

- [Luyu Song, Nonintersecting Unit Diagonals in Odd Square Arrays, arXiv:2610.33042 (2026)](https://arxiv.org/abs/2610.33042) Prior solution for squares. The present argument uses the block idea for general odd rectangles.
- [D. C. Fisher and S. L. Fitzpatrick, The Isometric Path Number of a Graph, JCMCC 38 (2001), Theorem 7](https://combinatorialpress.com/jcmcc-articles/volume-038/the-isometric-path-number-of-a-graph/) Related path-cover bound for rectangles.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
