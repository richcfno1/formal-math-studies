# When graph Bell numbers fail nearest-integer approximation

> Technical note for the Lean formalization. The main statement is [`GraphBell.duncanPeele`](../lean/Journal.lean). This study has not undergone journal peer review.

**Result.** Duncan and Peele asked whether the graphical Bell numbers of the complements of fixed powers of paths eventually round from a geometric sequence. The cube of the path gives a counterexample. Even nine successive terms cannot be obtained in this way. We prove a uniform lower bound on the error by extracting two real modes from a known recurrence. An independent derivation of that recurrence from stable partitions makes the full argument checkable in Lean.

## 1   A local obstruction

The graph $P_{n,k}$ joins positions of $[n]$ at positive distance at most $k$. The Bell number of a graph counts partitions of its vertex set into nonempty independent sets. Write $a_n$ for this count on the complement of $P_{n,3}$. We use the same distance rule at small orders and include the empty partition at order zero.

**Theorem 1.** For every $n\geq 0$ and every real pair $s,r$, put

$$E_n=\max_{0\leq j\leq 8}|a_{n+j}-sr^{n+j}|.$$

Then both inequalities hold simultaneously.

$$E_n\geq \frac{(119/100)^n}{6100},\qquad E_n>\frac{1}{2}.\qquad (1)$$

Definition 4.1 of [1] asks for equality to the nearest integer from some index onward. Even if ties may be resolved separately at each index, the second inequality rules out this property. Taking the start of a window above both the proposed cutoff and $k=3$ disproves Conjecture 4.1. The theorem permits different parameters on each window.

## 2   Counting unlabelled blocks

Number the positions from zero. Two positions are adjacent in the complement precisely when their distance exceeds $k$. A stable partition can therefore be encoded by sending each vertex to the greatest member of its block. The resulting function satisfies

$$i\leq f(i)\leq i+k,\qquad f(f(i))=f(i).\qquad (2)$$

Conversely, equal images define an equivalence relation. If $i\leq j$ have the same image, then $j\leq f(j)=f(i)\leq i+k$. Each image is fixed and dominates its entire fibre. Recovering the greatest members returns $f$, and taking fibres of the first encoding recovers exactly the given partition. No ordering of the blocks enters the count.

Insert a vertex at position zero and increase every old index by one. Each old image also increases by one, since a new smallest point cannot change a pre-existing maximum. The new point either forms a singleton or chooses a block whose old maximum $i$ satisfies $i<k$. The latter choices are in bijection with the fixed points of $f$ among the first $k$ positions. Removing position zero recovers the old map and identifies the choice uniquely.

For $k=3$, record the three indicators $u,v,w$ for fixed points at positions zero, one and two. A missing position contributes zero. A singleton leads to state $(1,u,v)$ in one way. Joining leads to $(0,u,v)$ in $u+v+w$ ways. In particular the empty partition has state $(0,0,0)$ and only a singleton is possible at its first extension.

The argument above applies to equivalence relations with independent classes, so it also counts partitions with several overlapping block intervals. Restricting blocks to intervals would change the problem.

## 3   A certificate for the recurrence

For a real function $W$ on the eight states define the extension operator and the functions $W_j$ by

$$(TW)(u,v,w)=W(1,u,v)+(u+v+w)W(0,u,v),$$

$$W_0=1,\qquad W_{j+1}=TW_j.$$

Let $L_n$ sum a function over all partitions at order $n$, using their states with multiplicity. The insertion bijection gives $L_{n+1}(W)=L_n(TW)$. Thus $a_{n+j}=L_n(W_j)$. The following eight scalar equalities are checked by substitution, one for each state.

$$W_8+3W_1+W_0=W_7+2W_6+W_5+5W_4+5W_3.\qquad (3)$$

For example, in state $(0,0,0)$ the entries from $W_0$ through $W_8$ are $1,1,2,5,15,37,87,208,515$. These are the initial counts. Applying $L_n$ to (3) gives the recurrence for every $n\geq0$. If $S$ denotes forward shift, this reads $P(S)a=0$, where

$$P(t)=t^8-t^7-2t^6-t^5-5t^4-5t^3+3t+1.\qquad (4)$$

This recurrence also follows from the generating function recorded by Heinz [2]. The interval containing a block of diameter three can have four integer points, which explains the parameter in that entry.

Having a linear recurrence alone leaves the approximation question open. The discussion in [3] identifies this distinction. We next show directly that two growing contributions survive in the sequence, without requiring a classification of the remaining roots.

## 4   Two real roots detected by the initial data

Put $\rho=119/100$. The signs of $P$ at $-2,-\rho,2,3$ are respectively positive, negative, negative and positive. For instance, $10^{16}P(-\rho)=-633683357141859$. Continuity gives roots in $(-2,-\rho)$ and $(2,3)$. Given $r\geq0$ choose the negative root, and otherwise choose the positive one. Either choice $z$ satisfies

$$\rho\leq|z|\leq3,\qquad |z-r|\geq1+|r|.\qquad (5)$$

Write $Q_z(t)=P(t)/(t-z)=\sum_{i=0}^7 c_i t^i$. If $p_i$ is the coefficient of $t^i$ in $P$, synthetic division gives $c_7=1$ and $c_{i-1}=zc_i+p_i$ for $7\geq i\geq1$. Put $F_z=Q_z(S)$. The recurrence and initial values in Section 3 yield

$$(F_z a)_{n+1}=z(F_z a)_n,\qquad (F_z a)_0=z^5(z^2-1).\qquad (6)$$

Indeed, the first identity follows from $(S-z)Q_z(S)a=0$. In the second, substituting the eight counts in $\sum c_i a_i$ cancels all powers except the seventh and fifth. It follows that

$$|(F_z a)_n|\geq \rho^n\rho^5(\rho^2-1)\geq 0.9\rho^n.$$

In the same descending order, the triangle inequality in synthetic division gives upper bounds $1,4,14,43,134,407,1221,3666$ on the absolute coefficients. Their sum is $5490$. This estimate is independent of the fitted parameters.

## 5   Nine observations suffice

Let $e_j=a_j-sr^j$ and $b=(S-r)a$. Then $b_j=e_{j+1}-re_j$. In the eight positions starting at $n$ we have $|b_j|\leq(1+|r|)E_n$. The operators commute because both are polynomials in the same shift. By (6),

$$(F_z b)_n=(z-r)(F_z a)_n.$$

The coefficient bound and (5) give

$$0.9(1+|r|)\rho^n\leq |(F_z b)_n|\leq5490(1+|r|)E_n.$$

Cancelling the positive factor proves the first assertion of (1). Since $\rho^{47}>3050$, the second follows for $n\geq47$.

**The first windows.** Define $l_i=2a_i-1$ and $u_i=2a_i+1$. If three successive terms round correctly, the three doubled geometric values lie in the positive intervals $[l_j,u_j]$. The square of the middle value equals the product of the other two. Consequently

$$D_i=\max\{l_{i+1}^2-u_i u_{i+2},\,l_i l_{i+2}-u_{i+1}^2\}\leq0.$$

The recurrence gives $D_i>0$ at each of the seven indices $6,13,20,27,34,41,48$. At $i=6$ the counts are $87,208,515$, and $173\cdot1029-417^2=4128$. All seven inequalities use only integer arithmetic after doubling.

A triple starting at $i$ lies in every nine-term window starting between $i-6$ and $i$. These seven ranges cover starts zero through 48. Together with the large-index estimate this proves Theorem 1.

## 6   Formal verification and scope

In Lean the object `Stable` consists of equivalence relations with a proof of independence. The equivalences `encoding` and `addVertex` implement the two bijections of Section 2. The theorem `tailEquiv` permits the lower cutoff to be raised to the original domain $n\geq\max(1,k)$. Thus auxiliary small orders cannot provide a spurious counterexample.

The module `Table` contains all values used for (3). The theorem `exactFilter` establishes (6) by polynomial identities. The bound `resolution` applies to any common error bound over the nine indices. The numerical checks for the first windows follow in `Early` and `Journal` from the same recurrence. The unconditional theorem `everyNine` supplies an index with error strictly above one half. Its consequence `duncanPeele` negates the universal claim.

As a separate test, a restricted-growth enumeration adds the next point to every compatible block or opens a single new block. For $0\leq k\leq5$ it agrees with the indicator method through order 11. The generating function coefficients are also checked through order 200 for $k=3$. These tests play no role in the proof.

Searches by article, conjecture wording and sequence located the recurrence and the discussion cited below. We found no explicit previous resolution of the nearest-integer claim. This search cannot establish priority. Our argument does not classify powers above three.

### References

[1] B. Duncan and R. Peele. [Bell and Stirling Numbers for Graphs](https://cs.uwaterloo.ca/journals/JIS/VOL12/Peele/peele5.pdf#page=9). Journal of Integer Sequences 12 (2009), Article 09.7.1, §§3–4.

[2] A. P. Heinz. [OEIS A276720](https://oeis.org/A276720), 2016. Set partitions with block interval size at most four.

[3] ProbXiv. [Discussion of the Duncan–Peele conjecture](https://probxiv.com/problems/bell-and-stirling-numbers-for-graphs), 2026. See the qualification on the recurrence interpretation.
