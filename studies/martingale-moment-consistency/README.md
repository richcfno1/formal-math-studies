# Consistency of absolute and quadratic moments across a martingale

At each date a record gives two numbers, $a_i=E|X_i|$ and $A_i=E X_i^2$. Can a single martingale taking values in $[-1,1]$ produce them all in order?

**A forward test is exact at every finite horizon.** Start with any specified finite law. Each record takes one piecewise linear equation and one capacity check. Successful updates preserve every feasible future continuation. Starting at zero, the constructed marginal at date $k$ uses at most $2k+1$ points.

[Technical notes and derivation](writeup/main.md) · [Lean results](lean/Main.lean) · [Executable rational scan](scripts/check.py)

## One update

Let $R$ be the current absolute value, with $a=E R$ and $A=E R^2$. Suppose the new record is $(b,B)$. Require $a\le b$ and $A\le B\le b$. At $B=A$ require $b=a$ and keep the current law. Otherwise solve for $0<t\le1$ in

$$
E[R\max(R,t)]+t(b-a)=B.
$$

Reject if $b-a>E[(t-R)_+]$. Leave states of magnitude at least $t$ unchanged. Split each smaller state over $-t,0,t$ as in [Kernel](lean/Kernel.lean), preserving its mean. This is enough to proceed without backtracking.

For fixed $b\in[a,1]$, take any $s$ with $E\max(R,s)=b$. The possible next second moments form exactly $[E\max(R,s)^2,b]$. The canonical update simultaneously minimizes $E[(|X|-u)_+^2]$ over compatible terminal laws for every threshold $u\ge0$. The magnitude distribution of every simultaneous minimizer is the same.

## A three-date obstruction

Starting at zero, any two rows below in their original order are consistent. All three together are impossible. With the first two rows fixed, the third second moment must be at least $25/64=100/256$ at the stated magnitude.

| Date | Expected magnitude | Second moment |
| --- | --- | --- |
| 1 | $1/4$ | $1/4$ |
| 2 | $1/2$ | $3/8$ |
| 3 | $9/16$ | $99/256$ |

## Formal scope

The Lean model uses finite real laws and mean-preserving kernels. The initial law may be asymmetric. The support bound concerns a marginal at one date, and uniqueness concerns only magnitudes. The formal statements do not quantify over arbitrary measure spaces. [Beiglböck and Nutz, Theorem 5.1](https://arxiv.org/pdf/1401.4698#page=18), gives a separate finite reduction for prescribed test expectations at a deterministic start. The inverse question and the specific scan here were posed in this study. The [search record](metadata.json) documents limited access to some indexes. Priority remains unverified. These are Apache-2.0 technical notes and code developed with ChatGPT, without peer review.

The rational checks compare 14,338 input cases with a separate interval test, confirm the three-date obstruction and compare 960 random martingale transitions against the constructed marginals at every real threshold. No calculation from the script enters the Lean proofs.

## Reproduction

Use Lean 4.37.1 with the Mathlib revision in [metadata](metadata.json). From the repository root run

```sh
python -B tools/verify_study.py studies/martingale-moment-consistency
python -B tools/validate_repo.py --strict-clean
python -B studies/martingale-moment-consistency/scripts/check.py
```

The [verification log](verification/verification.txt) covers compilation and leanchecker replay of 13 modules. The [audit report](verification/audit.txt) includes the core definitions, principal statements and axiom dependencies of all 93 results. See also the [checksums](verification/SHA256SUMS.txt).

The optional [Nanoda replay](verification/nanoda.json) covered 93 theorem targets with 14,797 declarations including dependencies. Put `leanexport` and `nanoda_bin` on PATH. In a disposable checkout retain the verifier build with `--keep-build`, then from the pinned Mathlib checkout run `lake env python -B /absolute/path/to/studies/martingale-moment-consistency/scripts/replay.py`. The build directory must be outside the study for strict validation.
