# Rectangle distance in a smallest obstruction to Frankl's conjecture

**Lean proves the conditional distance bound. Frankl's conjecture remains open in this study.**

Call a finite union-closed family $G$ *weak* if it is nonempty, all of its rows are nonempty, and every point occurs in at most half its rows. If there is a counterexample to Frankl's conjecture, there is a weak family of minimum size on the same point type. Conversely, adjoining the empty row to any weak family gives a counterexample.

Take such a minimum $G$. Let $T$ be any nonempty finite set of coordinates. Fix at least two distinct nonempty outside patterns in a family $Q$, disjoint from $T$ row by row. Form the rectangle $R$ by freely varying all bits in $T$ over each pattern in $Q$. Then

$$
\boxed{|G\triangle R|\ \ge\ 2^{|T|}+2.}
$$

The patterns in $Q$ need not occur in $G$, and $Q$ may fail to be union-closed. The distance counts insertions and deletions of individual rows. In every single direction **at least four rows of $G$ lack a partner** obtained by toggling that coordinate. At equality, certain patterns on these rows force columns with exactly half frequency.

The separate theorem `all_bases` allows **any** $Q$ disjoint from $T$ row by row, including the empty base and the empty pattern. If at most half the subsets of $T$ belong to $G$, its bound is $\min(|G|,2^{|T|}+2)$.

## Inspect the proof

[Technical notes](writeup/main.md) walk through the minimum over all candidate bases, the boundary case of a missing union and the equality test.

| Lean file | What to inspect |
| --- | --- |
| [TableDefs](lean/TableDefs.lean), [Minimal](lean/Minimal.lean) | Definitions, `subproblem_iff` and even cardinality |
| [Sections](lean/Sections.lean), [Distance](lean/Distance.lean) | Section counts, shared labels, `section_table` and `distance_eq` |
| [Cost](lean/Cost.lean), [Approx](lean/Approx.lean) | One-row changes, `budget`, `closed_loss` and `heavy_min` |
| [Strict](lean/Strict.lean) | The two equality exclusions and `nonempty_strict` |
| [Blocks](lean/Blocks.lean), [AllBases](lean/AllBases.lean) | `rectangle_gap` and `all_bases` |
| [Edges](lean/Edges.lean), [Tight](lean/Tight.lean), [Patterns](lean/Patterns.lean) | `four_unpaired`, `even_base_rigidity` and `forced_pattern` |
| [Sharp](lean/Sharp.lean) | `sharp_table` and `sharp_cost` show sharpness in the abstract model only |
| [Main](lean/Main.lean) | `obstruction_iff` assembles the necessary conditions |
| [Audit](lean/Audit.lean) | Definitions, primary statement types and all 65 theorem dependencies |

## Scope and sources

The source problem appears in [Bruhn and Schaudt, Section 1, page 1](https://arxiv.org/pdf/1309.3297#page=1). We require at least one nonempty member of the original family. The question about rectangles is posed here. [Long, Section 2, Lemma 3](https://hexagonmath.org/pdf/2612.01184v8#page=2) studies the minimum number of matched pairs in a direction under additional minimality assumptions. Our directional upper bound on matched pairs follows from a block distance estimate.

ChatGPT carried out the research and formalization. A search through 20 December 2026 covered the repository, related PRs, preprints, references and mathematical indexes with some access limitations. Priority is unverified. These Apache-2.0 technical notes have not been peer reviewed. No existence of a counterexample is asserted.

## Reproduce

Use Lean 4.37.1 and the Mathlib revision in [metadata.json](metadata.json). Set `MATHLIB_DIR` to the built checkout and, if needed, `LEAN_BIN_DIR` to the Lean binary directory. From the repository root run

```sh
python -B tools/verify_study.py studies/union-closed-rectangle-gap
python -B tools/validate_repo.py --strict-clean
```

[Verification log](verification/verification.txt) · [Audit output](verification/audit.txt) · [Checksums](verification/SHA256SUMS.txt)

The independent Nanoda check used all 65 audited targets and checked 7,744 declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
