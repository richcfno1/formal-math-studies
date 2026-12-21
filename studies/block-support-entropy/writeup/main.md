# Counting rows through the support of a union

## The question and the bounds

Let $F$ be a nonempty finite family of distinct sets closed under pairwise union. Assign its points to $k$ blocks. Let $X,Y$ be independent uniform rows, and write $S,T$ for the respective sets of blocks they meet. Suppose every block is met with probability at most $1/2$. In this note logs and entropies are in bits. Define

$$
 M=|F|,\quad L=\log_2 M,\quad K=H(S),\quad U=H(S\cup T).
$$

[Christopher D. Long's rank argument](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/union-products/support-rank.md) gives $L\le(k+1)K\le k(k+1)$. It bounds the amount of information that can be recovered from the two inputs by the log size of the entire family. Can one charge for information about the blocks met by the union as well?

The answer is yes. Our first estimate, `block_entropy`, is

$$
 \boxed{L^2\le(k+1)\big[(L+k)K-L(U-1)\big].} \tag{1}
$$

Our second estimate, `union_loss`, applies to any identically distributed independent random subsets $S,T$ of a $k$-point set with point probabilities at most $1/2$, on the finite uniform sample spaces used here. It says

$$
 K-U\le k\delta,\qquad
 \delta=1-h_2(1/4)=\tfrac34\log_2 3-1. \tag{2}
$$

The coefficient in (2) is sharp, as seen from independent uniform subsets. Substituting (2) and $K\le k$ into (1) gives `block_quadratic`,

$$
 \boxed{L^2\le(k+1)\big[k^2+L(1+\delta k)\big].} \tag{3}
$$

We do not claim sharpness in (3). Long's estimate can still be preferable when the affine dimension of the label vectors or $K$ itself is small.

## Independence of the private projections

For each row $x$, let $s(x)$ be its support in the set of blocks. Let $F_s$ be the fiber of rows with support $s$, and $m_s=|F_s|$. Read a uniform row of $F_s$ block by block in a fixed order. Assign to block $i$ the conditional entropy $w_{xi}$ of its contents given all preceding blocks, where $s=s(x)$. The weights are nonnegative, sum to $\log_2 m_s$ and vanish outside $s$. On any subset of blocks, their sum is at most the entropy of the projection there. This follows from the chain rule because conditioning on all earlier blocks can only decrease the entropy of the next observation.

In Lean, `info` of an observation $f$ on a uniform finite sample space $\Omega$ is the average of $\ln|\Omega|-\ln|f^{-1}(f(x))|$. The lemmas on cell refinements in Charges give diminishing increments directly by the logarithm inequality $\ln z\le z-1$. Applying the resulting set function inequality in a fixed order produces the weights in `charges`. The proof permits a separate choice of weights for every row.

Put $B_{yi}=\mathbf1_{i\notin s(y)}$ and

$$
 C_{xy}=\sum_i w_{xi}B_{yi}+\sum_i w_{yi}B_{xi}.
$$

For $s=s(x)$, $t=s(y)$, all projections of $F_s$ onto blocks missed by $t$ can be paired with all projections of $F_t$ onto blocks missed by $s$. Both projections can be read from the output union. Take any representatives of the two projections and form their union to see that the full product of projection sets is realized. Every output lies in $F_{s\cup t}$. Hence

$$
 C_{xy}\le\log_2 m_{s\cup t}. \tag{4}
$$

Only the recovery property and the union rule for the labels are needed for this step. They are explicit hypotheses of `label_bound`. The theorem `block_data` verifies both for the usual union of sets.

## Where the entropy of the union enters

The symmetric matrix $R=L\mathbf1\mathbf1^{\mathsf T}-WB^{\mathsf T}-BW^{\mathsf T}$ has entries $R_{xy}=L-C_{xy}$ in $[0,L]$ and diagonal $L$. By the half-frequency assumption,

$$
 \mathbb E C_{XY}\ge \mathbb E\log_2 m_S=L-K,\qquad \mathbb E R_{XY}\le K. \tag{5}
$$

Use the orthogonal projector $P$ onto the span of the all-ones vector and the $k$ columns of $B$. Since $P$ fixes these vectors, the Frobenius inner product of $P$ and $R$ equals the trace of $R$. Therefore

$$
 (ML)^2=\langle P,R\rangle^2\le(k+1)\sum_{x,y}R_{xy}^2,
 \qquad L^2\le(k+1)\mathbb E R_{XY}^2. \tag{6}
$$

This is a projector proof of the rank step in Long's argument. Allowing dependent columns costs nothing. Using $R_{xy}^2\le LR_{xy}$ here would give the earlier estimate.

To exploit (4), write $p(u)=m_u/M$ for *all* $2^k$ block patterns, including missing patterns. Define

$$
 A(u)=-\log_2\big(p(u)+2^{-k}\big).
$$

For each output label $u=s(x)\cup s(y)$, (4) gives $A(u)\le R_{xy}$ and the uniform term gives $A(u)\le k$. The sum of the arguments of the logarithms over all patterns is two. Normalizing by two and applying the cross entropy inequality to the law of $S\cup T$ gives

$$
 \mathbb E A(S\cup T)\ge U-1.
$$

The price $A$ can be negative. Its sign does not enter the next argument. Expanding $(L-R_{xy})(R_{xy}-A(u))\ge0$ and using $A(u)R_{xy}\le kR_{xy}$ gives

$$
 R_{xy}^2\le(L+k)R_{xy}-LA(u).
$$

Average, then apply (5) and (6) to prove (1). The extra bit comes from normalizing by two. It controls rare output patterns without a lower bound on their individual probabilities.

## A sharp additive estimate for binary observations

Write $h=h_2$. For independent copies $Z,Z'$ of a random variable in $[0,1]$ with $q=\mathbb E Z\ge1/2$, the scalar assertion is

$$
 H_0-G_0\le\delta,\qquad H_0=\mathbb E h(Z),\quad G_0=\mathbb E h(ZZ'). \tag{7}
$$

For each $y\in[0,1]$ the function $x\mapsto h(xy)-yh(x)$ is convex. When $y>0$, its derivative in the interior is
$y\log_2((1-xy)/(1-x))-y\log_2 y$, which is nondecreasing. Use continuity at the endpoints and the constant function for $y=0$.

First suppose $q=1/2$. Apply Jensen's inequality to this function at each fixed $y$ and then average over $y=Z'$. This gives

$$
 G_0-\tfrac12 H_0\ge\mathbb E h(Z'/2)-\tfrac12 h(1/2).
$$

Apply Jensen again with $y=1/2$ to get
$\mathbb E h(Z'/2)-\tfrac12 H_0\ge h(1/4)-\tfrac12 h(1/2)$.
Adding gives (7).

For larger $q$ put $a=1/(2q)$. Replace $Z$ by zero with probability $1-a$ independently in each copy. The new mean is $1/2$ and the entropy difference is $aH_0-a^2G_0$. Concavity gives $G_0\ge qH_0$, since $h(xy)\ge xh(y)$. Consequently

$$
 (aH_0-a^2G_0)-(H_0-G_0)=(1-a)((1+a)G_0-H_0)\ge0
$$

by $(1+a)q=q+1/2\ge1$. This completes (7).

Read the label bits in a common order. At each step, let $Z$ be the conditional probability that the next block is absent given the input label prefix. Its mean is at least $1/2$. The entropy increase in the input is $H_0$. Conditional on **both** independent input prefixes, the probability of absence in the union is $ZZ'$. The output prefix is determined by those two prefixes, so conditioning only on the output prefix gives an entropy increase of at least $G_0$. This is the chain-rule step of the entropy method for unions, as in [Chase and Lovett, Claim 4.1](https://arxiv.org/pdf/2211.11689#page=3). Summing the additive estimate (7) proves (2).

The proof in `ReadBits` inducts on finite sets of read coordinates. `rate_mul` factors the relevant fiber sizes on a product sample space. The conditional probabilities are evaluated only on observed prefixes, which have positive counts.

## Numerical consequences and conventions

From (3), for any $a\ge\delta$ with $a>0$,

$$
 L\le a k(k+1)+(k+1)+k/a.
$$

Indeed, if $L>ak(k+1)$ the term $(k+1)k^2$ on the right of (3) is at most $Lk/a$. Divide by $L$. The other case is immediate. The integer calculation $3^{306}<2^{485}$ gives $\delta\le77/408$ without any floating point estimates. Thus

$$
 L\le \frac{77}{408}k(k+1)+\frac{63}{10}k+1. \tag{8}
$$

For finite questions one can use (3) directly. At $k=10$, even replacing $\delta$ by $189/1000$ in (3) gives $L^2\le1100+31.79L$, which fails at $53$ and throughout $L\ge53$. This example is an arithmetic application of the formal bounds.

For the connection to Frankl's problem consider the incidence column of a point, the set of rows containing it. Assign each point to a maximal column containing its own, keeping each maximal point in its own block. A row meets a block exactly when it contains its representative. If all point frequencies are at most half, the hypotheses hold. This proves the size restriction and its strict-majority contrapositive. If columns repeat, `maximal_size` counts the tied maximal points separately. One may instead choose a single representative per distinct maximal column, assign all tied copies to it, and apply `block_size`. Unused points can be dropped. The formal block theorem also allows unused blocks and $M=1$.

For comparison, a shorter estimate is $U\ge K/2$. Reveal $T$ and read the bits of $S$ outside $T$. The chain weights for the input are recovered with probability at least $1/2$ per bit, and conditioning on $T$ can only decrease the entropy of the union. The auxiliary results `label_lower`, `block_coarse` and `block_param` record this and the effect of any separate multiplicative lower bound on $U$.

## Sources and limits

The parent conjecture is stated by [Bruhn and Schaudt, Section 1, page 1](https://arxiv.org/pdf/1309.3297#page=1). The quantitative question here was motivated by [Long's support-rank draft, Sections 1–3](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/union-products/support-rank.md). That work supplies the block formulation, conditional entropy charges, private projection comparison, low-rank matrix argument and application to maximal columns. Our study retains the output fiber size in (4), uses a bounded cross entropy correction in the second moment and derives the additive loss (2). The proofs in Lean are self-contained apart from the pinned Lean and Mathlib libraries. Priority of these refinements has not been established.

The exponent in (3) has leading coefficient $\delta$ even if all columns are maximal. At large $k$ this is still quadratic, while the full Boolean cube on $k$ points has $L=k$. There is no assertion that a counterexample exists, that a partition with few blocks can always be found, or that these bounds resolve Frankl's conjecture.
