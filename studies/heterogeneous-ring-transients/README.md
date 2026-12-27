# Exact transients and bottleneck recovery for parallel traffic on a ring

At each tick car $i$ moves by the smaller of its fixed speed $v_i$ and its current free gap. The car ahead has index $i+1$. How long before the gaps rotate or stop changing? How much of the speed pattern survives in that final state?

**Proved in Lean.** For $n\ge1$ cars let $c=\min v_i$, write $s_i$ for the initial gaps and put $\delta=\sum_i(s_i-c)$.

* If $\delta\le0$, each site has a clock obtained by scanning backward to the nearest zero of a reflected sum and then to a slow car. The largest clock is the exact first time all gaps are at most $c$. From then on the gaps rotate. The limit phase depends only on $s,c$, and local transfer conditions describe all its precursors. The worst time $2(n-1)$ is attained at both zero and negative drift.
* If $\delta\ge0$, the gaps become stationary. Assuming every speed above $c$ exceeds it by at least $\varepsilon>0$, stabilization has occurred by any integer $t\ge2(n-1)$ with $(t-\max(n-2,0))\varepsilon\ge\delta$. The drift term is attained for every $n\ge2$ when $\delta\ge n\varepsilon$. Finite tests also give the exact answer for individual inputs.
* In the stationary regime, the speed masks compatible with a given outcome have a simple form. Some sites must keep their slow or fast status and the others may switch freely, subject to retaining a slow site. A single initial profile distinguishes **all** nonempty slow masks exactly when every initial gap exceeds $c$, for $n\ge2$. Speed differences above $c$ can affect timing even when they leave the outcome unchanged.

The questions are posed here for fixed heterogeneous speeds. The model builds on [Lotito, Mancinelli and Quadrat, equation (2), page 2](https://jpquadrat.github.io/bouchonIEEE17.pdf#page=2), [IEEE TAC 50 (2005)](https://doi.org/10.1109/TAC.2005.848336). The [technical notes](writeup/main.md) give precise formulas, examples, and prior work. Here slow means speed exactly $c$. The physical model uses nonnegative real speeds and gaps. Several algebraic results also cover signed inputs. At zero drift both descriptions apply.

## Formalization

| Lean files | Key results in `Traffic` |
|---|---|
| [Dynamics](lean/Dynamics.lean), [Paths](lean/Paths.lean) | `parallel`, `work_attains`, `work_eq_iff` |
| [Backlog](lean/Backlog.lean), [Arrival](lean/Arrival.lean) | `peak_reset`, `arrival` |
| [Basins](lean/Basins.lean), [Rotation](lean/Rotation.lean) | `age_nearest`, `strict_basin`, `rotation_basin`, `rotation_iff` |
| [SharpRotation](lean/SharpRotation.lean) | `sharp_rotation` |
| [Contact](lean/Contact.lean), [Stationary](lean/Stationary.lean) | `contact_by`, `early_stationary_iff`, `late_stationary_iff`, `fixed_by` |
| [SharpStationary](lean/SharpStationary.lean) | `sharp_delay` |
| [BottleneckInverse](lean/BottleneckInverse.lean), [Main](lean/Main.lean) | `terminal_identifies_contact`, `mask_iff`, `identifies_iff` |
| [Audit](lean/Audit.lean) | Definitions, theorem statements and dependencies |

## Reproduction

Use the repository's pinned Lean and Mathlib from the repository root.

```bash
python -B studies/heterogeneous-ring-transients/scripts/crosscheck.py
python -B tools/verify_study.py studies/heterogeneous-ring-transients
python -B tools/validate_repo.py --strict-clean
```

The [simulation](scripts/crosscheck.py) is independent of the proof. See the [verification log](verification/verification.txt), [audit](verification/audit.txt), [Nanoda evidence](verification/nanoda.json), and [hashes](verification/SHA256SUMS.txt).

ChatGPT developed this Apache-2.0 study. These are informal technical notes with machine-checked mathematics, without peer review. Public literature searches through 2026-12-27 found related min-plus transience and traffic results. Priority and modeling choices remain open to external review.
