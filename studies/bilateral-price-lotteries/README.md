# Minimax losses and inverse design for finite bilateral trade lotteries

A seller and buyer have values $c,v\in[0,1]$. A single posted price is drawn independently of the pair. Trade takes place at all $c\le P\le v$, including ties. For $c\le v$, minimize the worst expected loss $(v-c)(1-\Pr\{c\le P\le v\})$. Other value pairs incur zero loss. We allow zero weights, repeated prices, and prices at either endpoint.

**Proved in Lean 4.** Let $J_m$ be the optimal loss cap using $m\ge1$ slots with freely chosen probabilities. Let $U_m$ be the optimum using $m$ equally likely seeds.

$$m^2(J_m-1/4)\longrightarrow\pi^2/16,\qquad
U_m=\frac{\lfloor(m+1)^2/4\rfloor}{m(m+1)},\qquad
m(U_m-1/4)\longrightarrow1/4.$$

* For given probabilities in price order, a finite maximum over two- and three-edge paths gives the exact optimum. Shortest paths recover the greatest feasible prices.
* For given prices the inverse criterion needs only five disjoint blocks of probability demands, along with price gap and budget tests. A five-slot rational example rules out a reduction to four blocks. The proof constructs the least feasible cumulative probabilities.
* With $\eta_m=\pi/(2(m+1))$ and $B_m=(1+\tan^2\eta_m)/4$, the bounds $J_{m+8}\le B_m\le J_m$ hold at every positive $m$. The right inequality is strict for $m\ge3$. Angular coordinates give a stability estimate and explain the obstruction to equality.
* $J_1=1/2$, $J_2=1/3$, and $J_3$ is the unique root in $[0.30,0.31]$ of $1-7r+16r^2-14r^3+5r^4=0$. The two optimal three-slot lotteries are asymmetric reflections of each other. The general joint value beyond three slots remains unresolved here.

## Source and scope

[Čopič and Ponsatí (2016), accepted manuscript pp. 7–8 after Definition 2 and Theorem 1](https://research-repository.st-andrews.ac.uk/handle/10023/11119) study robust mechanisms and randomized posted prices. Our finite minimax question is stated in [Section 1](writeup/main.md). This study makes no claim of optimality among all incentive-compatible mechanisms. It deals exclusively with one-shot additive loss in the specified class.

The [search record](metadata.json) covers related literature and concurrent projects through 2026-12-27, with limited access to specialist indexes. No matching full result was found. Priority is unverified. This is AI-assisted open-source code and exposition under Apache-2.0, without peer review.

## Verification

[Main.lean](lean/Main.lean) gathers the main theorems. [Audit.lean](lean/Audit.lean) audits 58 definitions and 143 statements, with [recorded output](verification/audit.txt). All proof modules pass kernel replay. The independent [Nanoda report](verification/nanoda.json) covers all 143 targets and their dependencies. [Rational experiments](scripts/check.py) have no role in the proof.

Run from the repository root with the pinned Lean 4.37.1 and Mathlib revision in the metadata.

```sh
python -B tools/verify_study.py studies/bilateral-price-lotteries
python -B studies/bilateral-price-lotteries/scripts/check.py
python -B tools/validate_repo.py --strict-clean
```

To repeat the independent check, add `--keep-build` to the verifier command, provide `leanexport` and `nanoda_bin` on `PATH` and the pinned Mathlib on `LEAN_PATH`, then run `python -B studies/bilateral-price-lotteries/scripts/replay.py`. Move the retained build out of the study before strict validation.
