# Quantitative correction in the standard MV-chain

## 1. Setting and question

Use $N(x)=1-x$ and $x\oplus y=\min(1,x+y)$ on $[0,1]$, extending both operations coordinatewise to the cube $[0,1]^I$. A rule $f$ maps the cube to $[0,1]$. Write $d$ for an upper bound on the uniform addition error. Throughout,

$$
f(0)=0,\qquad f(Nx)=1-f(x),\qquad
|f(x\oplus y)-(f(x)\oplus f(y))|\le d .
$$

A rule with $d=0$ is exact. We seek the threshold below which there is a unique exact rule within distance $2d$, and ask what obstructs this correction at the boundary.

Our starting point is Jean B. Nganou, [*Stone MV-algebras and strongly complete MV-algebras*, §4, pp. 12–13](https://arxiv.org/pdf/1502.02207#page=12). Definition 4.1 uses limits along ultrafilters. Proposition 4.2 gives homomorphisms by this construction, and Theorem 4.3 relates the maximal spectrum of a profinite product to the space of ultrafilters. Here all coordinates can take arbitrary real truth values. We formulate the quantitative question independently. No assumption of continuity, order preservation, anonymity or preservation of all constant functions enters the proof.

[`Good` and `Approx`](../lean/Laws.lean) use functions on real vectors with explicit cube hypotheses. Thus equality and distance of rules always refer to the cube. Values outside the cube have no role. For the empty index set the zero vector is its own negation, incompatible with the two exact requirements. The sharp examples already use three coordinates.

## 2. The Boolean obstruction

Let $p(A)=f(\mathbf1_A)$ for $A\subseteq I$. Boolean inputs are idempotent under $\oplus$. Therefore

$$
\min(p(A),1-p(A))=|p(A)-\min(1,2p(A))|\le d .
$$

In particular one may assume a separate bound $e$ on the left, always available with $e=d$. Suppose $0\le e<1/2$ and $e+d<1$. Call sets with $p(A)\le e$ losing, and call their complements winning. Exactly one of a set and its complement wins.

**Absorption.** If $x$ vanishes off $A$, then $\mathbf1_A\oplus x=\mathbf1_A$. For losing $A$, the inequality

$$
\min(1,p(A)+f(x))\le p(A)+d<1
$$

forces $f(x)\le d$. Every subset of a losing set thus loses by the split assumption and $d<1-e$. This is the only order property needed.

**Partition test.** The winning sets form an ultrafilter if and only if $I$ has no partition into three losing cells. Indeed, if two losing sets $A,B$ have winning union, use $A$, $B\setminus A$ and $(A\cup B)^c$. Otherwise losing sets are closed under finite unions. Complementation then gives the filter laws for winning sets. The dichotomy on complementary sets makes this filter maximal. Conversely, an ultrafilter must contain a cell in any three-cell partition. The formal predicate permits empty cells, which cannot create a spurious obstruction since one of two complementary cells wins. See [`extract` and `obstruction`](../lean/Coalitions.lean).

If $A,B,C$ witness failure, then

$$
1=p(C)+p(A\cup B)\le p(C)+p(A)+p(B)+d\le 3e+d .
$$

Consequently $3e+d<1$ suffices for the ultrafilter, and at equality a witnessing partition has $p(A)=p(B)=p(C)=e$. This last statement assumes $e>0$ to keep $e+d<1$ ([`critical_partition`](../lean/Main.lean)). With the automatic choice $e=d$ the open region includes every $d<1/4$.

## 3. From Boolean decisions to quantitative control

Write $U$ for the ultrafilter of winning sets and $t(x)=\lim_U x$. The limit exists by compactness of $[0,1]$ and is unique. Both basic operations are continuous, so $t$ is an exact rule. Its Boolean values are the membership test of $U$. These facts are proved in [Evaluation](../lean/Evaluation.lean), using Mathlib's `Ultrafilter` and `Filter.limUnder`. When $I$ is finite, a finite partition into singletons forces $U$ to select exactly one index.

For $d<1/2$ and an ultrafilter tracking the decisions $p(A)>1/2$, every vector supported on a set outside $U$ has score at most $d$. This follows from absorption since then $p(A)+d<1$. Define

$$
D x=x\oplus x,\qquad Hx=N(D(Nx)).
$$

These have scalar formulas $\min(1,2x)$ and $\max(0,2x-1)$. The rule commutes with each to within $d$. If $t(x)<1/2$, then $Hx$ is supported on $\{i:x_i\ge1/2\}$ outside $U$. Combining $f(Hx)\le d$ with its lower bound $2f(x)-1-d$ gives

$$
t(x)<1/2\quad\Longrightarrow\quad f(x)\le1/2+d .
\tag{1}
$$

Set $B=\sup_x(f(x)-t(x))$ on the cube. The range bounds give finiteness, and negation symmetry makes $B$ the uniform distance. A general estimate in [`repair_bound`](../lean/Doubling.lean) replaces $d$ on the right of (1) by any known excess bound $c\ge0$. It gives $B\le d+2c$. Indeed for $t(x)\ge1/2$, applying the bound $B$ to $Hx$ gives $2(f(x)-t(x))\le B+d$. For $t(x)<1/2$, apply $B$ to $Dx$. The output doubling loses at most $2c$ through truncation, so $2(f(x)-t(x))\le B+d+2c$. Take the supremum. In particular (1) gives $3d$, and at zero defect every exact rule is the evaluation of its unique Boolean ultrafilter.

### Why a third copy helps

Assume now $d<1/4$. We prove $B\le2d$. The difficult case is

$$
t=t(x)<1/2<f(x)=s.
$$

All other cases already give $2(s-t)\le B+d$ by the preceding doubling argument. Here $f(Dx)\ge1-d$. If $t<1/4$, then $t(Dx)<1/2$ and (1) forces $1-d\le1/2+d$, impossible. Hence $t\ge1/4$.

Use the MV term

$$
Kx=N\bigl(Nx\oplus N(Dx)\bigr).
$$

It has scalar value $\max(0,x+\min(1,2x)-1)$. Its score is at least $s-2d$ since $f(Dx)\ge1-d$. Split at a third.

* For $t<1/3$, $Kx$ is supported outside $U$ and $s\le3d$. Thus $s-t\le3d-1/4<2d$.
* For $1/3\le t<1/2$ we have $t(Kx)=3t-1$, including the boundary case. Therefore $B\ge s-2d-(3t-1)$. Using $s\le1/2+d$ gives $3(s-t)\le B+4d$.

If $B>2d$, every one of these estimates implies $s-t\le(B+2d)/2$, contradicting the supremum. This argument uses no attainment of $B$. See [`two_step` and `doubled_repair`](../lean/Carry.lean).

Any other ultrafilter differs on some Boolean test and incurs error at least $1-d$ there. Since $2d<1-d$, the correction is unique. Applying this result independently to each output coordinate proves the simultaneous version for arbitrary product codomains ([`quarter`, `unique_repair` and `product_repair`](../lean/Main.lean)).

## 4. Realizing the entire obstruction boundary

Take $I$ of size three. Fix $0\le e\le1/4$ and let $S(x)$ be the sum of its coordinates. Define the rule $f(x)=P(S(x))$ by

$$
P(t)=\begin{cases}
0&t=0,\\
e&0<t<3/2,\\
1/2&t=3/2,\\
1-e&3/2<t<3,\\
1&t=3.
\end{cases}
$$

It preserves zero and negation. All singletons score $e$ and all pairs $1-e$. Two distinct singletons already give addition error $1-3e$. We must check the same bound on **every real pair** of input vectors.

Write $a=S(x)$, $b=S(y)$ and $t=S(x\oplus y)$. We have $\max(a,b)\le t\le\min(3,a+b)$. A zero input gives equality in the rule. Otherwise:

* If $t<3$, then $P(t)\le1-e$ while $P(a)+P(b)\ge2e$. This gives the upper error bound $1-3e$. At $t=3$, monotonicity and $b\ge3-a$ give $P(b)\ge1-P(a)$, so there is no error.
* For the reverse error, $t>3/2$ gives at most $e$. If $t\le3/2$ and $a,b$ both lie below $3/2$, the same bound follows from $P(a)+P(b)=2e$ and $P(t)\ge e$. If exactly one input is tied, $t$ is tied and the reverse error is $e$. We have $e\le1-3e$ throughout.
* The remaining possibility $a=b=t=3/2$ is impossible. Each output coordinate dominates both inputs. Equality of totals therefore implies $x=y=x\oplus y$, making every coordinate zero or one. The sum cannot be $3/2$.

This is [`score_lower`, `score_upper`](../lean/Score.lean), [`tie_break` and `panel_approx`](../lean/Critical.lean). The rule is discontinuous. The exact boundary established here concerns unrestricted rules, with no assertion for continuous approximants alone. Any exact rule picks a singleton and hence incurs error $1-e$ on that test. In particular $e=d=1/4$ forces distance at least $3/4$ and the estimate $2d$ fails. See [`sharp_boundary` and `sharp_quarter`](../lean/Main.lean).

## 5. Experiments and scope

The Boolean pattern alone can mislead. For instance the continuous rule $(S(x)+\operatorname{median}(x))/4$ has the same Boolean outputs at $e=1/4$. The vectors $(1,1/2,0)$ and $(1,0,1/2)$ give error $3/8$. The [exploration script](../scripts/explore.py) checks that example and tests the five-level replacement on full rational grids with denominators up to six. The Lean proofs are independent of grid tests.

The multiplier two is a proved upper bound. Its optimality is a separate problem. The sharp threshold here is the largest open defect range supporting this uniform guarantee, with a matching obstruction even to the Boolean ultrafilter. Literature checks through 2026-12-27 found no matching quantitative result in the sources examined. Index coverage was incomplete and the priority of these results has no independent confirmation.
