# Negative roots and strict interlacing for generalized Lah polynomials

> Technical notes for the [Lean formalization](../README.md). This independent reproof is an informal, unreviewed exposition. No priority claim is made.

[Žigon Tankosič, Conjecture 10, p. 14](https://cs.uwaterloo.ca/journals/JIS/VOL26/Tankosic/tank2.pdf#page=14) asks for real-rootedness of the row polynomials of the $(\ell,r)$-Lah numbers. [Shankar, Theorem B and Table 1](https://arxiv.org/pdf/2609.15651#page=14) already cover that property, including the $(r,r)$ initialization. The formalization here takes an elementary route through signs and the motion of roots under differential operators.

For $\ell,r\ge1$ and $n\ge r$, the polynomial $P_n$ has a zero of multiplicity $r$ at the origin and $n-r$ distinct simple negative zeros. The nonzero zeros of $P_n$ and $P_{n+1}$ strictly interlace. These claims are `Lah.multiplicities` and `Lah.strict_interlacing`. The theorem `Lah.conjecture10` directly quantifies over complex roots and concludes that each is a nonpositive real.

## 1. From the objects to the recurrence

A counted object consists of $\ell$ partitions of $\{1,\ldots,n\}$ into $k$ nonempty lists. The list minima agree as sets across the partitions. The first $r$ elements must be in different lists in each partition. Within each partition order the blocks by increasing minimum to obtain a canonical representation.

[Partitions.lean](../lean/Partitions.lean) flattens the lists into a sequence of tokens. Label $t+1$ has token $2t$. Every block with minimum $t+1$ ends in marker $2t+1$. Deleting all tokens at least $2t$ recovers the restriction to the first $t$ labels. Indeed, any deleted marker belonged to a block all of whose elements also disappear.

The new largest element either starts a singleton in every partition or joins a previously present list in every partition. In the second case inserting before an element or directly before an end marker accounts for all positions. A partition with $n$ labels and $k$ blocks gives $n+k$ slots. The choices in the $\ell$ partitions are independent. Up to the first $r$ labels only singleton creation is permitted.

Let $L(n,k)$ denote the cardinality of the resulting finite family. Deleting the largest label recovers the old tuple and the insertion choice uniquely. [Deletion.lean](../lean/Deletion.lean) and [Counting.lean](../lean/Counting.lean) prove the resulting recurrence, with missing entries understood as zero.

$$L(r,k)=[k=r],\qquad L(n+1,k)=L(n,k-1)+(n+k)^\ell L(n,k).$$

For $P_n(X)=\sum_k L(n,k)X^k$ and $E_a p=Xp'+ap$ this says

$$P_{n+1}=XP_n+E_n^\ell P_n.$$

Since $E_n(X^rp)=X^r E_{n+r}p$, the normalized rows satisfy

$$P_{r+m}=X^rF_m,\qquad F_0=1,\qquad F_{m+1}=XF_m+E_{2r+m}^{\ell}F_m.$$

This is the bridge `Lah.formula28` in [Polynomial.lean](../lean/Polynomial.lean). For instance $\ell=r=2$ gives $F_1=X+16$ and $F_2=X^2+52X+400$.

## 2. A more general recurrence

For each $m\ge0$ take $b_m>0$ and shifts $0<a_{m,i}\le a_{m+1,i}$ for $0\le i<\ell$. Set

$$T_m=\prod_{i<\ell} E_{a_{m,i}},\qquad F_0=1,\qquad F_{m+1}=XF_m+b_mT_mF_m.$$

Theorem `Lah.interlacing` proves the simple negative root property and strict interlacing in this setting. We give the two root comparisons used in the induction.

**One shift.** Suppose $p$ has degree $m$, positive leading coefficient and simple negative roots $u_0<\cdots<u_{m-1}$. Set $u_m=0$. For $a>0$, $E_ap$ has a root $v_i$ in every $(u_i,u_{i+1})$. Indeed its value at $u_i$ is $u_ip'(u_i)$, alternating in sign and ending negative, while its value at zero is $ap(0)>0$. The degree stays $m$, so these roots exhaust the polynomial and are simple. The degree-zero case has no roots. This is formalized in [Euler.lean](../lean/Euler.lean).

**Comparing two shifts.** Suppose $q$ has degree $m+1$ and simple negative roots $w_j$ with $w_j\le u_j$ for $j<m$. Assume its leading coefficient is positive. For $b\ge a>0$ the $i$th root of $E_bq$ is strictly left of $v_i$ for $i<m$. This follows at once if $w_{i+1}\le v_i$. Otherwise $w_i<v_i<w_{i+1}$. At $x=v_i$ compare

$$\frac{E_ap(x)}{p(x)}=a+\sum_{j<m}\frac{x}{x-u_j},
\qquad \frac{E_bq(x)}{q(x)}=b+\sum_{j\le m}\frac{x}{x-w_j}.$$

Each matching pair of poles lies on the same side of $x$. Decreasing the pole increases the term since $x<0$. The extra pole lies to the right and contributes a strictly positive term. Thus the second quotient is positive while the first vanishes. The second increases from negative infinity on this interval, so its zero precedes $v_i$. See [Compare.lean](../lean/Compare.lean).

## 3. Preserving the root positions

Maintain the invariant that $F_m$ has roots $u_i$ as above and the roots $v_i$ of $T_mF_m$ satisfy $u_i<v_i<u_{i+1}$. At $m=0$ the conditions are empty. The positive factor $b_m$ preserves signs. At $u_i$ the next row has the sign of $T_mF_m$, and at $v_i$ it has the sign of $v_iF_m(v_i)$. Together with positivity at zero and the sign far to the left, these tests locate its $m+1$ roots $w_i$ so that

$$w_i<u_i<v_i<w_{i+1}\quad(i<m),\qquad w_m<0.$$

This proves strict interlacing. To recover the invariant for the next step, apply the two-shift comparison successively along the products $T_m$ and $T_{m+1}$. For $i<m$ the resulting root of $T_{m+1}F_{m+1}$ is to the left of $v_i<w_{i+1}$. Each individual shift moves its root rightward, so the same root is above $w_i$. The last root is between $w_m$ and zero. This completes the induction in [Rows.lean](../lean/Rows.lean).

Taking all $b_m=1$ and $a_{m,i}=2r+m$ gives the normalized Lah rows. Multiplication by $X^r$ adds exactly $r$ zero roots because the normalized row has no root at zero. [LahResult.lean](../lean/LahResult.lean) transfers these conclusions to the original polynomial and its complex roots.

## Reproducing the examples

From the study directory run `python -B scripts/check.py`. These finite computations are separate from the formal proof.
