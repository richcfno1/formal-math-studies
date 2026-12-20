# Source and scope

Sundarrajan R., Murugan V.. Ars Combinatoria 168 (2026), 123–137. [Gap-vertex labellings of generalized Petersen graphs, Conjecture 4.1](https://doi.org/10.61091/ars168-08).

## Formal claim

The parameters are integers with n ≥ 3 and 1 ≤ k < n/2. Colors are ranges of labels over open neighborhoods. Every edge must connect different colors, and translating all labels by one preserves every range.

See `GP.solution`, `GP.classification`, `GP.equivalent`, `GP.large`, `GP.stepTwo`, `GP.reflected` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the journal record and the earlier public classification by Troy Valiyaparampil. The index of the earlier work explicitly reports the complete solution. This separate formalization combines periodic words and modular slope estimates. No priority claim is made.

- [Troy Valiyaparampil, The Gap-Vertex Number of Generalized Petersen Graphs, proof and Lean archive v1.0.0 (1 December 2026)](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.0) Earlier full-range solution of Conjecture 4.1.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
