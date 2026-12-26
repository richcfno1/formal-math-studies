# Robust periodic Lipschitz quadrature and sharp arithmetic stability

**Resolved for the model below.** A uniform grid minimizes worst-case integration error in the presence of outliers. How fast the error rises as probes move off that grid depends on a greatest common divisor.

On a circle of circumference one, sample a real 1-Lipschitz function with unrestricted constant component. Place $n\ge1$ probes in cyclic order before sampling. Repeated sites are allowed. At most $e$ readings are flagged as erased, at most $s$ others can have arbitrary errors, and all remaining errors have absolute value at most $\eta\ge0$. A deterministic rule sees all reports and flags and estimates the integral under absolute loss.

Write $d=2s+e$ and $L=d+1$. The [main results](lean/Main.lean) are as follows.

* A finite guarantee exists exactly when $d<n$. The smallest attainable error over all placements and all rules is then
  $$R_*=\eta+\frac{n+d(d+1)}{4n^2}.$$
  For $L<n$, attaining this minimum requires equal gaps. For $L=n$, every placement is optimal.
* When $d<n$, for each placement with cyclic gaps $g$ there is a rule attaining the minimax error $R(g)$. For fixed flags this rule is monotone and 1-Lipschitz in the maximum norm on visible reports. When $s>0$, a rule affine on unflagged data cannot give any finite guarantee.
* For $0<d<n$, uniform linear control of gap deviations is possible exactly when $\gcd(n,L)=1$. In that case let $0<u<n$ solve $uL\equiv1\pmod n$ and put $\Delta=4(R(g)-R_*)$. Then
  $$-(n-u)\Delta\le \frac{2d}{n}(g_i-1/n)\le u\Delta.$$
  **Both constants are sharp** even along arbitrarily small perturbations of the grid.
* If $\gcd(n,L)>1$, one can move in a nonzero centered direction of period $L$. Along each such ray the first-order cost vanishes, with the following exact formula for sufficiently small steps
  $$n\Delta=(n-L)\sum_i(g_i-1/n)^2.$$
  The right side is a lower bound for $n\Delta$ on every mesh. The proofs also determine the local polynomial along arbitrary centered directions.

For instance, with one hidden error and no flagged losses, the five-site grid has radius $\eta+11/100$ and sharp constants $3$ on the left and $2$ on the right. At six sites the optimum is $\eta+1/12$. The perturbation $t(1,-1,0,1,-1,0)$ raises the six-site radius by exactly $t^2/2$ for small positive $t$. See the [technical notes](writeup/main.md) for proofs and examples.

## Proof map

All declarations belong to `Robust`.

| Claim | Modules and selected theorems |
| --- | --- |
| Periodic mesh and exact integrals | [Runs](lean/Runs.lean), [Arc](lean/Arc.lean), [Canopy](lean/Canopy.lean) · `tent_eval`, `roof_area` |
| Comparison, decoding and impossibility | [Envelope](lean/Envelope.lean), [Recovery](lean/Recovery.lean), [Lower](lean/Lower.lean) · `compare`, `directed`, `fixed_minimax`, `no_affine` |
| Consecutive losses and global remainder | [Counting](lean/Counting.lean), [Windows](lean/Windows.lean), [Stability](lean/Stability.lean), [Saturation](lean/Saturation.lean) · `count_bound`, `burst_loss`, `stability`, `saturated` |
| Local law, inverse and optimal constants | [LocalLaw](lean/LocalLaw.lean), [Resonance](lean/Resonance.lean), [Inversion](lean/Inversion.lean), [Sharpness](lean/Sharpness.lean) · `ray_law`, `slope_kernel`, `stride_window`, `optimal_coefficients` |
| Combined conclusions | [Main](lean/Main.lean) · `finite_iff`, `optimal_design`, `optimal_layout`, `arithmetic_transition`, `sharp_energy`, `five_sites`, `six_sites` |

## Context and scope

[Bosserhoff, Section 1, pp. 938–939 (2008)](https://www.jucs.org/jucs_14_6/the_bit_complexity_of/jucs_14_06_0938_0955_bosserhoff.pdf#page=1) formulates worst-case Lipschitz quadrature. [Ettehad and Foucart, Section 1 (2020)](https://arxiv.org/abs/2004.00192) treat recovery with observation errors. We formulate the periodic mixed-error design and stability questions here. The literature check on 2026-12-26 did not establish priority. These are AI-assisted technical notes, without peer review.

The formal model uses continuous edge functions with endpoint identifications. The notes give the elementary correspondence with periodic signals. The bounds assume fixed designs and deterministic errors. The decoder is a variational formula. No runtime or adaptive sampling claim is made.

## Reproduce

From the repository root with Lean 4.37.1 and the [pinned Mathlib revision](../../mathlib-pin.txt) built as in [VERIFICATION.md](../../VERIFICATION.md), run

```sh
python -B tools/verify_study.py studies/robust-lipschitz-quadrature
python -B tools/validate_repo.py --strict-clean
python -B studies/robust-lipschitz-quadrature/scripts/check_designs.py
```

The optional last step uses Python's standard library. It independently sums squares of merged gaps on 2,353 meshes of orders 1–7, checks every admissible deletion budget, and tests six perturbations using integer arithmetic. No script output is an input to Lean.

[Audit.lean](lean/Audit.lean) exposes the definitions and checks all 114 theorem dependencies. See the [build log](verification/verification.txt), [audit](verification/audit.txt), [independent Nanoda record](verification/nanoda.json) and [checksums](verification/SHA256SUMS.txt).
