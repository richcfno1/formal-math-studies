# Hooks in a fixed column and marked parts of a partition

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Cuthbertson conjectured a coefficient inequality comparing hook lengths in column $m$ with parts of size $m-1$. We prove a sharper inequality for every positive hook length, with an exact boundary for equality. Deleting the hook leaves the marked part. The rows above that mark determine all hook lengths that could have produced it and the exact size of the exceptional set. A second proof factors the difference of the two formal series.

## 1. A sharp comparison

For positive $d$ let $A_d(n)$ count all occurrences of the part $d$ in partitions of $n$. Let $H_{d,k}(n)$ count cells in column $d+1$ whose hook length is $k$, across the same partitions. The hook consists of the cell, the cells to its right in the same row and the cells below it in its column.

**Theorem 1.** For $d,k\geq 1$ and $n\geq 0$,

$$H_{d,k}(n+k)\leq A_d(n),\qquad (1)$$

with equality exactly when $n<2d+k-1$. Also $H_{d,k}(n)\leq A_d(n)$, with strict inequality for $k\geq2$ exactly when $n\geq d$.

Cuthbertson [1, p. 13] asks for positivity of a difference of series for $k\geq m\geq2$. With $d=m-1$, its coefficient of degree $n$ is $A_d(n)-H_{d,k}(n)$ by [1, Theorem 4]. In particular, positivity must allow initial zeros. The sentence after the conjecture compares $A_d(n+k)$ with $H_{d,k}(n)$. Both comparisons follow since appending a part 1 preserves a marked occurrence and shows $A_d$ is nondecreasing.

The shift in (1) is best possible. A one-row partition of $d+k$ has the required hook, whereas $A_d(d-1)=0$. For a shift of $k+b$ with $b\geq1$, simply place $b-1$ ones below this row. For fixed $n,d$, equation (1) gives the exact stabilization range in [1, Theorem 5].

## 2. Removing and inserting a hook

Write a partition in decreasing order, allowing ties. A marked occurrence of $d$ splits this list as $M=(U,d,V)$. All entries of $U$ are at least $d$ and all entries of $V$ are at most $d$. Different positions of the mark in a run of equal parts are distinct.

Take a hook counted on the left of (1), with $j$ cells to its right and $i$ below, so $k=j+i+1$. Erase the hook. Its row of length $d+j+1$ becomes a marked row of length $d$. Each of the next $i$ rows loses one cell, becoming a row in $[d,d+j]$. Move these rows above the mark. The earlier rows all have lengths greater than $d+j$, and the rows left below the mark have lengths at most $d$. The output is a marked partition of $n$.

**Theorem 2.** Fix a marked partition $M=(U,d,V)$ of $n$. The positive hook lengths for which $M$ is an output are precisely

$$s_M(j)=j+1+\#\{u\in U:u\leq d+j\},\quad j\geq0,\qquad (2)$$

where entries are counted with multiplicity. For each such length the preimage is unique.

**Proof.** The shortened leg rows give the count on the right. The function $s_M$ is strictly increasing, so the hook length fixes $j$. Conversely, split $U$ immediately before its first entry at most $d+j$, or at the end if none exists. Place a new row of length $d+j+1$ at this split. Increase every entry of the remaining suffix of $U$ by one and append $V$, discarding the marked row. The new partition has size $n+s_M(j)$. The indicated hook has length $s_M(j)$ and deletion returns $M$. This proves Theorem 2 and the inequality (1).

For example, take $M=((6,4,4,2),2,(1))$. The possible lengths are $2,3,6,7,9,10,\ldots$. To reconstruct length 6 choose $j=2$. The original partition is $(6,5,5,5,3,1)$ with the marked cell in row 2 and column 3.

| Arm | Shortened rows | Length |
|---|---|---|
| 0 | $(2)$ | 2 |
| 1 | $(2)$ | 3 |
| 2 | $(4,4,2)$ | 6 |
| 3 | $(4,4,2)$ | 7 |
| 4 | $(6,4,4,2)$ | 9 |

## 3. The exceptional lengths

**Corollary 3.** For a given marked partition $M$ the number of positive lengths missed in (2) equals the number of rows above the mark.

**Proof.** Put $h=|U|$. For $j\geq n$ all entries of $U$ are at most $d+j$, so $s_M(j)=j+h+1$. Among lengths $1$ through $n+h$ exactly $n$ occur, corresponding to $0\leq j<n$. Every larger length occurs. In the example the four missed lengths are $1,4,5,8$.

There is a direct way to list them. Read $U$ from the bottom up as $u_1\leq\cdots\leq u_h$. The missed lengths are

$$u_r-d+r,\qquad 1\leq r\leq h.\qquad (3)$$

Indeed, entries equal to $d$ account for the initial gap before $s_M(0)$. For $j>0$ the entries equal to $d+j$ account for the jump between $s_M(j-1)$ and $s_M(j)$. Their indices in (3) start one past the number of entries strictly below $d+j$ and end at the number at most $d+j$.

The formula explains the exact boundary for (1). If length $k$ is missed then $M$ contains its marked part, $u_r=d+k-r$, and at least $r-1$ more parts of size at least $d$. Thus

$$n\geq d+(d+k-r)+(r-1)d=2d+k-1+(r-1)(d-1).$$

For each $n\geq2d+k-1$ put the single part $d+k-1$ above the mark and fill out the rest with ones below. Equation (3) misses $k$. This gives the desired strictness.

Equivalently, the unbounded sequence of hook lengths in (2) and the $h$ exceptional lengths in (3) form a disjoint partition of all positive integers. This description depends only on the rows above the mark, so any condition on the suffix $V$ can be imposed throughout the bijection. For example, it applies unchanged when $V$ must have distinct parts.

The sharper shift leaves a short initial interval of equality. For $d=2,k=5$ the first positive gap occurs at $n=8$. The first gap is 1. The next six gaps are $2,5,9,17,23,38$.

## 4. A formal series calculation

Work in the ring of integer formal series in $q$. Use the notation

$$P_t=\prod_{a=1}^{t}(1-q^a)^{-1},\quad G_t=\prod_{a>t}(1-q^a)^{-1},\quad E_d=(1-q^d)^{-1}.$$

For fixed degree $n$, factors with $a>n$ can be omitted. Thus the infinite products require no analytic convergence. In the notation of [1], $P_t=1/(q;q)_t$, $G_t=1/(q^{t+1};q)_\infty$.

Set $B_{d,j}=P_j\prod_{a=1}^{j}(1-q^{d+a})$ and $t=k-1$. Write $A_d$ and $H_{d,k}$ also for the generating functions. Marking a part gives $A_d=q^d E_d G_0$. On setting $j=l-1$ and $i=k-l$, the second summand of [1, Conjecture 1] becomes

$$H_{d,k}=q^{d+k}G_t T_{d,t},\quad T_{d,t}=\sum_{i+j=t}q^{di}P_i B_{d,j}.\qquad (4)$$

One can see the hook interpretation directly. Rows above the hook contribute $G_{d+j}$. Below it, the $i$ leg rows have a mandatory width $d+1$ and residual diagram in an $i$ by $j$ box. The latter contributes $P_i P_j/P_t$ by the Gaussian binomial recurrence. Rows below the leg contribute $P_d$. With the hook row included, this gives $q^{d+k+di}G_{d+j}P_dP_iP_j/P_t$, the indicated term. For the box formula one may split according as all $i$ rows are positive or at least one is empty. The first case removes a column of height $i$ and the second removes an empty row. This gives the same recurrence and boundary values as $P_iP_j/P_{i+j}$.

**Lemma 4.** For $d\geq1$ the sum collapses to

$$T_{d,t}=\sum_{i+j=t}q^{di}P_j.\qquad (5)$$

**Proof.** First replace $B_{d,j}$ in (4) by $B_{d-1,j}$ and denote the resulting sum by $V_t$. Multiply by $1-q^t=q^j(1-q^i)+(1-q^j)$. Lower $i$ by one in the first term and $j$ by one in the second. The new weights on $i+j=t-1$ are $q^{d+j}$ and $1-q^{d+j}$ times the summand of $V_{t-1}$. Thus $V_t=P_t$ by induction. Now use $B_{d,j}=B_{d-1,j}+q^dB_{d,j-1}$ for $j>0$. It gives $T_{d,t}=P_t+q^d T_{d,t-1}$ for $t>0$. Iteration proves (5).

## 5. Factoring both differences

Set $D_t=E_d P_t-T_{d,t}$. Lemma 4 and $P_{t+1}-P_t=q^{t+1}P_{t+1}$ give $D_0=q^d E_d$ and

$$D_{t+1}=q^d(D_t+q^{t+1}E_d P_{t+1}).$$

Consequently $D_t=q^{d+t}L_t$, where

$$L_0=E_d,\qquad L_{t+1}=q^{d-1}L_t+E_d P_{t+1}.$$

Every coefficient of $G_t L_t$ is positive. For $t=0$ this follows from the factor $G_0$. For $t>0$ the summand $E_d P_t$ in $L_t$ includes the geometric series for part 1. Substituting $G_0=P_t G_t$ in (4) proves

$$A_d-q^{-k}H_{d,k}=q^{2d+t}G_t L_t.\qquad (6)$$

The unshifted difference is $q^k$ times (6) plus $(1-q^k)A_d=q^d E_d P_t G_{t+1}$. This additional term has nonnegative coefficients, positive in every degree from $d$ onward if $k\geq2$. Both terms vanish below degree $d$. This proves Theorem 1 directly for the printed series.

**Verification.** The formal series statements are `ColumnHooks.conjecture_one` and `optimal_shift`. Products in $G_t$ are defined by stabilized coefficients. The separate list argument verifies deletion, its inverse on the image, and Corollary 3 via `erase_injective`, `image_iff`, `missing_count` and `missing_iff`. The identification of the two models in §4 and the explicit list (3) are informal arguments. No hook generating function identity is assumed to verify the conjecture. Independent enumeration tested 96,209 cells outside column one in partitions through size 24.

### Reference

[1] P. Cuthbertson, [Fixed Hooks in Arbitrary Columns of Partitions](https://math.colgate.edu/~integers/z28/z28.pdf), INTEGERS 25 (2025), A28, Theorems 4–5, p. 3, and Conjecture 1, p. 13.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
