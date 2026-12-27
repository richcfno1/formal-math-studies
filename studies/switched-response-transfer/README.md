# Identifying hidden responses in switched linear systems

Suppose a laboratory can probe a linear system before and after a single switching step. A separate input and output can each be tested against the common probes. Can we recover the response between that private pair after an arbitrary sequence of switches?

**At the least state dimension, the first undetermined length always contains a word allowing every real response.** For a direct block of rank $h$, test through length $h+1$. If either private port has a nonzero measurement, length $h$ suffices. Both horizons are sharp at every rank, counting the empty word as length zero.

Read the [proof guide](writeup/main.md) for the hypotheses, examples and sharp error bounds. The theorem index is in [Main.lean](lean/Main.lean) and [metadata.json](metadata.json).

## Using the test

For real finite-dimensional port and state spaces $P,Q,X$, the data are

$$
H=KJ,\qquad G_a=KT_aJ,\qquad r=Kx,\qquad \ell=yJ.
$$

Here $J:P\to X$, $K:X\to Q$, $T_a:X\to X$, $x\in X$ and $y:X\to\mathbb R$ are hidden. Modes $a$ can be arbitrary. A query asks for $yT_wx$. No sequence consistency among the measured blocks is required.

Start with $B_0=\operatorname{span}(r)$ and $C_0=0$. Iterate both subspaces by

$$
W\longmapsto W + \sum_a G_a(H^{-1}W).
$$

The inverse denotes a subspace preimage. **All responses through length $n$ are identified** exactly when

$$
B_n\subseteq\operatorname{im}H,\qquad H^{-1}C_n\subseteq\ker\ell.
$$

Only linear subspace operations appear. For a finite set of modes the test avoids enumerating the exponentially many words. The [decision proof](lean/Decision.lean) covers unequal hidden coordinates, and [Delay.lean](lean/Delay.lean) characterizes when the last step is needed.

For example, take $H(u,v)=(v,0)$, one shift block $G=I_2$ and $r=\ell=0$. The shared chain is $0,\operatorname{span}(1,0),\mathbb R^2$. All least-dimensional fits agree through one step. At two steps, every real number occurs.

## Stability

* For a length-$n$ word, [an exact difference identity](lean/Sensitivity.lean) has $2n+3$ signed terms. If the absolute values of those directional measurement errors are at most $\varepsilon$, the response error is at most $(2n+3)\varepsilon$. [Two one-dimensional systems](lean/SharpError.lean) attain equality for each length.
* For scalar records with pivot at least $s>0$, other coordinates in $[0,1]$, and entrywise errors at most $0\le\varepsilon\le1$, the [exact worst case](lean/Scalar.lean) is

$$
\frac{1}{s^{n+1}}-\frac{(1-\varepsilon)^{n+2}}{(s+\varepsilon)^{n+1}}.
$$

These error models differ. The first depends on probe choices and can be ill-conditioned in entry coordinates.

## Research status

This study poses its own inverse problem. [Petreczky and van Schuppen](https://arxiv.org/pdf/1010.5160#page=29) study partial realizations from truncated switched-system data. The order formula has a classical [block minimum-rank counterpart](https://arxiv.org/pdf/math/0608130#page=3). The contributions proposed here concern scalar recovery, first ambiguity, sharp horizons and perturbations under the four-block protocol. See the [literature notes](writeup/main.md#8-literature-and-scope). Priority is unverified. The work was produced by ChatGPT and has had no external peer review. It uses the repository's Apache-2.0 license.

The [exact checks](scripts/check.py) include 600 dimension inequalities, delay witnesses through rank 11, 2,520 signed error identities, 160 equality checks, 480 scalar estimates and 1,440 entrywise bounds.

## Reproduction

Use Python 3.10 or newer and Lean 4.37.1 with `MATHLIB_DIR` set to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python -B studies/switched-response-transfer/scripts/check.py
python -B tools/verify_study.py studies/switched-response-transfer
python -B tools/validate_repo.py --strict-clean
```

The [verification log](verification/verification.txt) covers compilation with warnings as errors and `leanchecker` replay of all 11 proof modules. The [audit](lean/Audit.lean) prints 55 definitions, checks 22 principal statements and inspects all 79 theorem dependencies. See the [audit output](verification/audit.txt) and [checksums](verification/SHA256SUMS.txt). The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The optional [Nanoda check](scripts/replay.py) exported every audited theorem and its dependencies. The [report](verification/nanoda.json) covers 19,672 declarations. To repeat it, put `leanexport` and `nanoda_bin` on `PATH`. From the repository root in a disposable checkout run

```sh
study="$PWD/studies/switched-response-transfer"
python -B tools/verify_study.py "$study" --keep-build
(cd "$MATHLIB_DIR" && lake env python -B "$study/scripts/replay.py")
```

Move the retained `$study/.build` outside the checkout before strict validation.
