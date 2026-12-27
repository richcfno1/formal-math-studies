# Recovering disc costs from shortest-path ties in the weighted Hanoi graph

**Proved in Lean 4.** Imagine a three-peg Hanoi machine with an unknown positive integer price for moving each disc. Insert one larger test disc with a price $w$ of your choosing. It starts on peg 0 and must finish on peg 1. Count how many ordered pairs of configurations of the other discs allow **both** an optimal walk moving the test disc once and an optimal walk moving it twice.

These counts over positive $w$ determine every price, in disc order, even when the number of original discs is unknown. Keeping only each count modulo three suffices. A tie is recorded once per pair of endpoints, independently of how many optimal walks have those endpoints.

## How much of the spectrum is needed?

Let $C$ be the minimum cost to transfer the original full tower between distinct pegs. For a nonempty tower it is the largest positive probe with a nonzero count. Its count is one. Given $C$, retain the $B$ consecutive probes $C,C-1,\ldots,C-B+1$, with $1\le B\le C$.

| Information available | Necessary and sufficient for a uniform guarantee |
| --- | --- |
| Capacity $C$ | $C\le 2B$ |
| Capacity $C$ and the number of original discs | $C\le 2B+2$ |

The second row quantifies over all pairs of lists of equal length. It does not assert that every particular length needs that width. The obstructions use two original discs in each machine. Both thresholds hold for exact counts and for residues modulo three.

[Technical notes](writeup/main.md) give the proof, the decoder, a numerical example, and limits of the observation model.

## Proof map

| Modules | Principal results in `DiskMetric` |
| --- | --- |
| [Pegs](lean/Pegs.lean), [Moves](lean/Moves.lean) | Legal moves, finite walks, projection and first exit |
| [Corners](lean/Corners.lean), [Geodesics](lean/Geodesics.lean) | `corner_optimal`, `path_bound`, `optimal_iff`, `tie_iff` |
| [Histogram](lean/Histogram.lean) | `average_eq` and `spectrum` compute counts by shifts of coefficients |
| [Coefficients](lean/Coefficients.lean), [Separation](lean/Separation.lean) | `first_disagreement`, `visible_iff` |
| [Recovery](lean/Recovery.lean), [Decoder](lean/Decoder.lean) | `distinguish`, `scan_exact`, `decoder_exact` |
| [Probes](lean/Probes.lean), [Main](lean/Main.lean) | `inverse_observations`, `threshold`, `fixed_threshold` and exact collision families |

## Provenance

The forward question extends [Romik, §2](https://arxiv.org/pdf/math/0310109#page=5). [Hinz et al., Theorem 3.5](https://doi.org/10.1016/j.ejc.2004.04.009) count shortest-path ties in the unit-cost problem. [Hinz and Mehiri, Theorem 1](https://arxiv.org/pdf/2605.16956#page=3) give a weighted recurrence for perfect towers. We pose the inverse problem and its truncation questions here. Literature coverage is incomplete and priority remains unverified. This study has not been peer reviewed.

## Reproduction

Run from the repository root with Lean 4.37.1 and the Mathlib revision in [metadata.json](metadata.json).

```sh
python -B studies/hanoi-geodesic-spectrum/scripts/exhaust.py
python -B tools/verify_study.py studies/hanoi-geodesic-spectrum
python -B tools/validate_repo.py --strict-clean
```

The Python check uses the standard library. Its output is independent of the proof. The verifier compiles all modules with warnings as errors, checks the [audit](verification/audit.txt) and performs [kernel replay](verification/verification.txt).

The additional [Nanoda check](verification/nanoda.json) records 115 export targets, source and tool hashes, configuration and results. To repeat it, compile the listed modules in order with the same dependencies, prepend the isolated build directory to `LEAN_PATH` and run `leanexport Main --` followed by every target in that record. Pipe the bytes to `nanoda_bin config.json` with the recorded `config` as that file. The standard verifier does not include this separate check.
