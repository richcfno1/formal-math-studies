# Sharp load radii for phase locking on cycles

**Resolved** · Question formulated here · ChatGPT · Apache-2.0

For which radii does **every** linear solution on a unit cycle with edge differences bounded by $r$ admit a sine-law solution with edge differences bounded by $\arcsin s$? In this node problem the phase differences come from real potentials and sum to zero. The answer depends on the number of nodes even when all edges have identical capacity.

Write $A=\arcsin$, $n\ge3$, $0\le r\le s\le1$. Define

$$
H_n(s,r)=\min_{k=0,\dots,\lfloor n/2\rfloor}
\left[A(s)+kA(s-2r)+(n-1-k)A\left(s-r\frac{n-2k}{n-1-k}\right)\right].
$$

The guarantee holds exactly when $H_n(s,r)\ge0$. Each score is realized by a load with at most three values. In the edge problem one can instead prescribe the sum $w$ of the principal edge angles. For that extension the test is $H_n(s,r)\ge |w|$.

* At positive capacity the full radius $s$ works at zero turn exactly for $n=3,4$.
* At $s=1/2$ and $r=24839/50000$ the guarantee fails for five nodes and holds for six.
* A single trigonometric inequality decides the guarantee simultaneously over all sizes. At zero turn and $0<s<1$ the finite radius exceeds the uniform one by order $1/n$.

The [technical notes](writeup/main.md) give the proof, the scalar test and the connection to [Dörfler, Chertkov and Bullo, Supporting Information, Lemma 4 and Theorem 3](https://motion.me.ucsb.edu/pdf/2011v-dcb-pnas.pdf#page=12). The results concern static feasibility and uniqueness up to an additive constant. Dynamical attraction and arbitrary lifts of circular phases are outside the claim. Research priority is unverified.

## Proof map

| Modules | Main results in `PhaseLock` |
| --- | --- |
| [Arc](lean/Arc.lean), [Flatten](lean/Flatten.lean), [Spectrum](lean/Spectrum.lean) | Pair replacements, existence of a selected minimizer and the profile bound |
| [Closure](lean/Closure.lean), [WorstCase](lean/WorstCase.lean), [Threshold](lean/Threshold.lean) | Unique edge state, matching load witnesses, finite margin and radius |
| [Relaxation](lean/Relaxation.lean), [Limit](lean/Limit.lean) | Continuous relaxation, uniform radius and quantitative convergence |
| [Cap](lean/Cap.lean), [Tangent](lean/Tangent.lean), [Correction](lean/Correction.lean) | Full capacity, one-point test, lower bound on the gap |
| [Reversal](lean/Reversal.lean), [RingModel](lean/RingModel.lean), [Main](lean/Main.lean) | Exact counterexample, node equations and two-sided rate |

## Reproduction

With the pinned toolchain on the path, run these commands from the repository root.

```sh
python -B tools/verify_study.py studies/kuramoto-cycle-threshold
python -B tools/validate_repo.py --strict-clean
```

See the [entry point](lean/Main.lean), [audit](lean/Audit.lean), [kernel replay](verification/verification.txt), [axioms](verification/audit.txt) and [hashes](verification/SHA256SUMS.txt). For the independent [Nanoda check](verification/nanoda.json), place compiled modules on `LEAN_PATH`. In a temporary directory run `leanexport Main --` followed by the recorded targets, directing output to `proof.ndjson`. Save the recorded `config` object as `config.json` and run `nanoda_bin config.json`.
