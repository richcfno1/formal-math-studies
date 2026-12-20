# Source and scope

Xin Lu Tan, Mark Daniel Ward. INTEGERS 14 (2014), G06. [On Kotzig’s Nim, Conjectures 4.20 and 4.21 on p. 25](https://math.colgate.edu/~integers/og6/og6.pdf#page=25).

## Formal claim

Play starts with vertex zero already visited, permits passing over visited vertices and forbids landing on them. The two numbered claims are reflections of the same normal-play game. The least eventual period is ten.

See `Kotzig.conjecture420`, `Kotzig.conjecture421`, `Kotzig.periods`, `Kotzig.first_clockwise`, `Kotzig.first_back` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the journal statements and searched for the two residue classifications. Arun's indexed preview and Liang's account describe partial progress. Some full texts and citation lists were unavailable. No prior complete residue formula was identified in the accessible material.

- [Srinivas Arun, Geography, Kotzig’s Nim, and variants, Theoretical Computer Science 1023 (2025), 114957](https://doi.org/10.1016/j.tcs.2024.114957) The indexed description records reflection and partial progress on Conjecture 4.21. The full publisher text was unavailable in the source audit.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
