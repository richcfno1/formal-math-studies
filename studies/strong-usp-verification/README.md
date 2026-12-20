# Checking strong uniquely solvable puzzles is coNP-complete

**Verdict.** The answer to the verification question is yes. Given a list of distinct ternary words of the same width, deciding whether they form a strong uniquely solvable puzzle (SUSP) is coNP-complete under polynomial-time many-one reductions. Both dimensions may vary. The main theorem is [`SUSP.strongUSP_coNPComplete`](lean/USP/Main.lean).

[Anderson, Ji and Xu, SAT 2020](https://doi.org/10.1007/978-3-030-51825-7_32), §3.2, p. 470, raised the question after Lemma 3. See also [§8, p. 30 of the expanded version](https://arxiv.org/pdf/2301.00074#page=30) and [Anderson and Le, §6, p. 18](https://arxiv.org/pdf/2307.06463#page=18). No prior resolution was found in the [search through 2026-12-20](notes/literature.md). Priority is unverified. This is a Lean study with technical notes and has not been peer reviewed.

## What the proof does

Permute three copies of the rows independently. A puzzle is strong if every choice of three permutations that are not all equal has a position where exactly two copies show their respective target letters. Identifying a failing puzzle with a hypergraph that admits another perfect matching gives an efficient certificate of failure. The main difficulty is that only certain hypergraphs arise from ternary words.

The reduction realizes a suitable family of hypergraphs by explicit columns. Two cyclic families of triples force any alternative matching to encode a solution of the source three-dimensional matching instance. For **every** source input $I$, Lean proves that the output is valid and

$$
\operatorname{compilePuzzle}(I)\in\mathrm{StrongUSP}
\quad\Longleftrightarrow\quad I\notin\mathrm{3DM}.
$$

The proof also recovers the number of alternative matchings from a residue of a restricted power of one fixed integer tensor. The compiler does not need to evaluate that sum. See [the construction and proof](writeup/main.md).

## Review guide

| Question | Lean declarations |
| --- | --- |
| What is the exact language? | [`Strong` and `exactlyTwo`](lean/USP/Puzzle.lean), [`Cert.valid`](lean/USP/Validity.lean), [`Cert.StrongUSP`](lean/USP/Language.lean) |
| Does the definition agree with small examples? | [`source_example` and `negative_example`](lean/Main.lean), including the puzzle $\{12,33\}$ from [Anderson and Le, p. 14](https://arxiv.org/pdf/2307.06463#page=14) |
| Which triples survive? | [`color_injective`](lean/USP/Columns.lean), [`support`](lean/USP/Support.lean), [`extraction`](lean/USP/Core.lean) |
| How does a matching pass through the construction? | [`linearize_iff`](lean/USP/Linearize.lean), [`target_iff`](lean/USP/Matching.lean), [`strong_reduction`](lean/USP/Reduction.lean) |
| How is running time proved? | [`compile_time`](lean/USP/Time.lean) for the compiler, [`polytime_check` and `encoded_witness_length`](lean/USP/Membership.lean) for failure certificates |
| Where is completeness proved? | [`compiled_valid`, `compile_strong`, `bad_complete` and `strongUSP_coNPComplete`](lean/USP/Main.lean) |
| What is the tensor consequence? | [`residue_eq_matching_count`](lean/USP/Arithmetic.lean), [`fixed_readBlock` and `zeroBlock_coNPComplete`](lean/USP/Fixed.lean) |

The study uses the [local CSlib source subset](notes/dependencies.md) for its multitape Turing machine model and the existing theorem [`ThreeDM_npComplete`](lean/CslibFrontier/Computability/Complexity/Problems/ThreeDimensionalMatching.lean). The proof of recognition and the reduction are under [lean/USP](lean/USP/). The local verifier checks all modules against the repository's Lean and Mathlib pins.

### Scope and conventions

- `Cert.encTable` encodes a width and a list of rows. Width and entries use unary encodings. Letters $0,1,2$ correspond to $1,2,3$ in the expanded preprint. Repeated rows, wrong lengths and out-of-range letters are rejected. The empty table and the single empty word satisfy the permutation criterion at their valid widths.
- The 3DM input size is unary. Repeated candidate edges are harmless. An out-of-range coordinate makes the input a no-instance. The empty list at size zero is a yes-instance. The padding step makes the output dimensions positive in every case.
- The classification concerns **recognition**. It gives no new bound on SUSP capacity or the exponent of matrix multiplication. It does not separate P from coNP.

## Reproduce from the repository root

Use Lean 4.37.1, Python 3.10 or newer, Git and a built Mathlib checkout at the revision in [mathlib-pin.txt](../../mathlib-pin.txt). Set `MATHLIB_DIR` to the checkout if it is not in a standard location described in [VERIFICATION.md](../../VERIFICATION.md). The study does not need an external CSlib checkout.

```sh
python -B tools/verify_study.py studies/strong-usp-verification
python -B tools/validate_repo.py --strict-clean
```

The [study verifier](scripts/verify.py) compiles the local import graph in a temporary directory with warnings treated as errors. Set `LEAN_JOBS` to control parallel builds. [Audit.lean](lean/Audit.lean) prints definitions, theorem types and dependencies. It also checks all declarations, including private and generated ones, against the three permitted axioms. The verifier requires `leanchecker -v` to replay exactly the listed modules. When both `leanexport` and `nanoda_bin` are installed it independently checks the named SUSP theorems as well.

Inspect the [verification log](verification/verification.txt), [audit output](verification/audit.txt) and [checksums](verification/SHA256SUMS.txt). An optional finite illustration, `python -B studies/strong-usp-verification/scripts/example.py`, enumerates the normalized permutation pairs for two six-row puzzles differing in a single cell. Its output is not used by Lean.
