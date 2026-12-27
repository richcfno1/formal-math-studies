# Sharp stability and gauge recovery for signed Ising correlations

**Verdict — resolved for finite sign-character models.** Can a tiny deficit in the comparison with a ferromagnet conceal a large change of couplings? The answer depends on the size of the minimal parity representations. A circuit of length $N$ can conceal a discrepancy of order $x$ behind deficits of order $x^{N-1}$, and this is the worst possible exponent at fixed $N\ge2$ away from the singular boundary.

The question here is motivated by [Newman, Section 1, equations (1.4)–(1.9)](https://math.nyu.edu/~newman/disordered_ising_systems.pdf), especially the signed pair connectivity formula. The quantitative inverse question and the general character setting are specified in the [technical notes](writeup/main.md). No published open question is attributed to Newman.

## What the code proves

Let $c_i$ be sign characters on a finite group. Use the density proportional to $\prod_i(1+t_i c_i)$, with $|u_i|\le t_i<1$ for the comparison. For a probe $a$, sum $\prod_B t_i-e\prod_B u_i$ over inclusion-minimal sets $B$ whose characters multiply to $a$. The result controls the gap $\langle a\rangle_t-e\langle a\rangle_u$ from both sides for $|e|\le1$, with explicit factors tending to one at high temperature. This determines equality and all weighted leading terms.

If each $c_i$ is nonconstant, equality in absolute value at every interaction is equivalent to $u_i=t_i c_i(y)$ for **one common** group element $y$. Put

$$
 K=\frac{\prod_i(1-t_i^2)}{Z(t)Z(u)},\qquad
 r=\max(1,N-1),
$$

where $Z$ uses uniform averaging. For $0\le b<1$, if every absolute correlation deficit is at most $K b^r$, one $y$ achieves error at most $2b$ on all couplings and at most $b^r$ on each $t_i>b$. The exponent parameter $r$ can be reduced using the actual largest minimal representation. The sharpness family works at every size $N\ge2$.

## Proof map

All names are in `Frustration`.

| Module | Audit landmarks |
| --- | --- |
| [Characters](lean/Characters.lean) | `orthogonal`, `atom_below`, `no_loop` |
| [Replicas](lean/Replicas.lean) | `fourier`, `core_cost`, `replica_identity` |
| [Control](lean/Control.lean) | `part_pos`, `term_lower`, `term_upper` |
| [Defect](lean/Defect.lean) | `pack_reps`, `gap_sandwich`, `absolute_saturation` |
| [Consistency](lean/Consistency.lean) | `width_bound`, `circuits_suffice`, `recover_signs` |
| [Inverse](lean/Inverse.lean) | `inverse_bound`, `global_rigidity`, `gauge_covariance` |
| [Circuit](lean/Circuit.lean) | `circuit_formula`, `star_circuit` |
| [Sharpness](lean/Sharpness.lean) | `circuit_loss`, `model_sharp`, `exponent_obstruction` |
| [Rates](lean/Rates.lean) | `transfer` for arbitrary filters |
| [Main](lean/Main.lean) | `leading_defect` for anisotropic monomial rays |

The results cover repeated, vanishing and multi-spin interactions. The visibility assumption is specific to inverse recovery. Constant characters cannot reveal their coupling through normalized moments. There is no thermodynamic limit here. The literature search recorded in [metadata](metadata.json) is incomplete. Priority is unverified. These are Apache-2.0 research notes with no peer-review claim.

## Reproduction

With the repository's Lean and Mathlib pins available, run from its root.

```sh
python -B tools/verify_study.py studies/ising-frustration-defect
python -B tools/validate_repo.py --strict-clean
```

[Audit](lean/Audit.lean) lists all named theorems. The standard [verification](verification/verification.txt) and [axiom report](verification/audit.txt) are accompanied by the independent [Nanoda run](verification/nanoda.json). To repeat the latter, after compiling the modules export `Main` with `leanexport Main --` followed by the recorded targets, redirect to `proof.ndjson`, save the report's `config` object as `config.json` and run `nanoda_bin config.json` in that directory. The exports are transient.
