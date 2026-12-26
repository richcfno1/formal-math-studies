# Reconstructing discrete barcodes from a window of interval ranks

**Proved in Lean 4.** An observation reports the number of bars covering each query interval of at most $w+2$ vertices. Which observations are possible? How uncertain are the missing ranks, and can one return a barcode minimizing the largest error across all queries and all explanations?

Local inequalities decide feasibility. Two completions $L,U$ attain all the lower and upper bounds simultaneously. Every integer between the bounds of a single query is possible. The least worst-case integer error is half the largest gap, rounded up. At any feasible error budget $s$, the **pointwise least** covering rank table is

$$
Z_s(i,d)=\max\{L(i,d),U(i,d)-s\}.
$$

Mixed differences of this table produce the requested barcode. The hard part is that clipping all entries together preserves the rank inequalities. Increasing the lower table and clipping at the upper one can fail, even on four vertices.

[Read the technical notes](writeup/main.md) for the parametrization, minimax proof, sensitivity bounds and examples. These results use the sup metric on interval ranks. They make no claim about bottleneck distance between barcodes.

## Proof map

| File | Main declarations in `BarWindow` |
| --- | --- |
| [Intervals](lean/Intervals.lean) | `rank_sum`, `rank_iff`, `recover`, `reconstruct` |
| [Flows](lean/Flows.lean) | `propagated_shape`, `extend_reconstruct` |
| [Envelopes](lean/Envelopes.lean) | `sandwich`, `erode_fit`, `erode_add` |
| [Windows](lean/Windows.lean) | `glue`, `representations` |
| [Fibre](lean/Fibre.lean) | `feasible`, `least_ball`, `attainable`, `covers_iff`, `minimax`, `least_centre` |
| [Stability](lean/Stability.lean) | `high_stable`, `stable`, `sharp` |
| [Main](lean/Main.lean) | `identifiable`, `geodesic`, `asymmetry` |

## Provenance

[Ashley et al., Definitions 1.1–1.2 and Theorem A](https://arxiv.org/pdf/2602.09011#page=2) study the fibre of the Betti curve. We pose the extension to observed rank windows and optimal recovery here. The extremal couplings have precedents in [Nutz and Wang, Theorem 2.2 and Corollary 2.4](https://arxiv.org/pdf/2002.08717). The notes explain the relation. Priority remains unverified. This is a computational research study without peer review.

## Reproduction

Run from the repository root with Lean 4.37.1 and the Mathlib revision in [metadata.json](metadata.json).

```sh
python -B studies/barcode-window-reconstruction/scripts/exhaust.py
python -B tools/verify_study.py studies/barcode-window-reconstruction
python -B tools/validate_repo.py --strict-clean
```

The Python check uses the standard library. Its output is independent of the proof. The verifier compiles all modules with warnings as errors, checks the [audit](verification/audit.txt) and performs [kernel replay](verification/verification.txt).

The additional [Nanoda check](verification/nanoda.json) records 109 export targets, source and tool hashes, configuration and results. To repeat it, compile the listed modules in order with the same dependencies, prepend the isolated build directory to `LEAN_PATH` and run `leanexport Main --` followed by every target in that record. Pipe the bytes to `nanoda_bin config.json` with the recorded `config` as that file. The standard verifier does not include this separate check.
