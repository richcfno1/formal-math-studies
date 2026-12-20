# Source and scope

Grahame Erskine, Terry S. Griggs, Robert Lewis, James Tuite. Ars Mathematica Contemporanea 26 (2026), P3.09. [Mutually avoiding Eulerian circuits, Problem 6.6 on p. 26, with definitions on p. 2](https://doi.org/10.26493/1855-3974.3220.12a).

## Formal claim

At all intermediate times the walkers must occupy distinct nonadjacent vertices. The classification concerns four internally disjoint paths of length at least two between two hubs. Other problems in Section 6 are separate.

See `Avoid.main`, `Avoid.lower`, `Avoid.Lengths.classification` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Checked the source analysis and searched for the authors, Problem 6.6 and nonbipartite doubly Eulerian graphs. No prior construction covering every requested order was found. The catalog had no matching study. The search cannot establish priority.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
