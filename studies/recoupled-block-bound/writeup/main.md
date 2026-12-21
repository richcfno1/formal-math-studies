# Retaining a projection estimate while changing partners

A finite union-closed family $F$ has $M>0$ distinct rows. Map its ground elements to a set $I$ of $k$ blocks. Write $S(x)$ for the set of blocks meeting row $x$. Each block must meet at most half of the rows. All logarithms are natural. Write $L=\ln M$, use subscript $0$ for two independent uniform rows and omit the subscript for a single uniform row.

## 1. What can change

Choose a tag $T(x)$ determining $S(x)$, and a set $C(x)\subseteq I$ for each row. If $i\notin C(x)$ then **every** row with tag $T(x)$ must agree with $x$ on the contents of block $i$. Taking $C(x)=I$ always works. A smaller choice permits more changes of partners.

A law $\pi$ is supplied as two maps from the same nonempty finite uniform space into $F$. This covers rational joint laws by repeating atoms. Call it admissible if

$$
 (x,C(y),S(y)\cap C(x))
$$

has exactly the independent law, both in this orientation and with the two inputs swapped. In Lean this is equality of all expectations of functions of the displayed data. The full first row is retained. In particular both marginal laws are uniform. Independent sampling works. One may also start with the uniform space of ordered pairs, permute it preserving both active sets and both restricted hit sets, and use the original left row with the permuted right row.

Set $H=H(T)$ and $U=H_\pi(S(x)\cup S(y))$. For $b\ge0$ define

$$
 B=(L+2b)H-L\big(U-\ln(1+2^k e^{-b})\big).
$$

Then

$$
 L^2\le(k+1)B. \tag{1}
$$

At $b=k\ln2$ the logarithmic overhead is one bit. For singleton blocks $T=S$ determines the entire row, so one may take $C$ empty and pair each row with itself. On the one-element powerset this gives union counts $(2,2)$ in four draws in place of $(1,3)$. On $k$ independent copies the gain in $U$ is $k(\ln 2-h(1/4))$ with binary entropy in nats. This illustrates the change of output law. It does not assert a better size bound for that particular family.

## 2. Testing the matrix

Write $p_i(x)=\mathbf1_{i\notin S(x)}$. Let

$$
 Q(x,y)=d(x)+d(y)+\sum_i (V_i(x)p_i(y)+V_i(y)p_i(x)),
 \quad
 \kappa=k+1-2\mathbb E Q(x,x)+\mathbb E_0 Q(x,y)^2 .
$$

For arbitrary real $d,V$ and $t\ge0$ we have $\kappa\ge0$ and

$$
 \big(L-tH-L\mathbb E_0(Q-t)_+\big)_+^2\le \kappa B . \tag{2}
$$

Equation (1) sets $Q=0,t=0$. For a normalized test put $z_i=1-2p_i$ and
$Q(x,y)=\sum_i(a_i(x)z_i(y)+a_i(y)z_i(x))$. Assume

$$
 \mathbb E a_i z_i=e_i,\quad
 \mathbb E a_i^2=e_i-e_i^2,\quad
 \mathbb E a_i a_j=(\mathbb E a_i z_j)(\mathbb E a_j z_i)=0\quad(i\ne j),
$$

where the distinct-index restriction applies to the last pair of equalities. Expansion gives $\mathbb E Q(x,x)=\mathbb E_0 Q^2=2\sum_i e_i$. Thus for $t>0$ and **any supplied bound** $\mathbb E_0 Q^4\le D$,

$$
 \big(L-tH-LD/t^3\big)_+^2\le \left(k+1-2\sum_i e_i\right)B . \tag{3}
$$

Here $(q-t)_+\le q^4/t^3$. The fourth moment and both expectations defining $\kappa$ still refer to the original sampling law.

In any fixed order let $u_i=z_i-\mathbb E[z_i\mid z_{<i}]$, $v_i=\mathbb E u_i^2$. Set $a_i=u_i/(1+v_i)$ and $e_i=v_i/(1+v_i)$. The stated identities follow from orthogonality of the later error to every earlier variable and $\mathbb E u_i z_i=v_i$. Lean also constructs this choice and proves (3) with $D=192k^2$ in `predicted_transport`.

Indeed, hold $y$ fixed in one direction of the test and let $d_i=a_i(x)z_i(y)$. Given the earlier hits of $x$, its conditional mean is zero, its conditional second moment is at most one and $|d_i|\le2$. For a partial sum $A$,

$$
 (A+d_i)^4\le A^4+4A^3d_i+8A^2d_i^2+12d_i^2.
$$

After $n$ steps the second moment is at most $n$. The next fourth moment increases by at most $8n+12$, so the fourth moment after $k$ steps is at most $12k^2$. Add the reversed direction using $(a+b)^4\le8(a^4+b^4)$ and average. See [the application](proof-guide.md) for a choice of pairing that retains this bound.

## 3. Two nonnegative summands

Use the private projection argument of [Long, Sections 1–3](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/union-products/support-rank.md). Within each tag class, expose block contents in a fixed order on a uniform row. Assign each row $x$ the chain-rule entropies $w_i(x)$ of its class. These are nonnegative, vanish off $C(x)$ and on misses, and sum to the log class size. Put

$$
 f(x,y)=\sum_i w_i(x)p_i(y),\qquad R(x,y)=L-f(x,y)-f(y,x).
$$

The entropy assigned to any subset of blocks is at most the log of the number of projections of the class onto those blocks. Indeed, dropping the other blocks from the conditioning histories only increases the chain-rule sum. In the union of two rows we can recover each input on blocks missed by the other. Any combination of the two private projections occurs in a row with the same union support by closure. Hence, if $q$ is the distribution of $S$ on a uniform row,

$$
 0\le -\ln q(S(x)\cup S(y))\le R(x,y)\le L.
$$

Also $R(x,x)=L$ and $\mathbb E_0R\le H$, since each miss has probability at least $1/2$ and the mean log class size is $L-H$.

The two summands subtracted from $L$ are visible from their respective sides. To transfer a **truncation** we need a positive decomposition. Define

$$
 m(x,y)=\max\{f(u,y): C(u)=C(x),\ S(u)\cap C(y)=S(x)\cap C(y)\}.
$$

The set contains $x$. Every candidate satisfies $f(y,u)=f(y,x)$, so $m(x,y)+f(y,x)\le L$. Both views determine $m$, since the two active sets and the two restricted supports determine the candidate set and each candidate's value. Consequently

$$
 R(x,y)=(m(x,y)-f(x,y))+(L-m(x,y)-f(y,x))=A+B'
$$

is a sum of nonnegative terms visible from the left and the right respectively. For $b\ge0$,

$$
 \mathbb E_\pi\min(R,b)
 \le \mathbb E_0[\min(A,b)+\min(B',b)]
 \le \mathbb E_0\min(R,2b).
$$

For arbitrary additive transfers the factor two is sharp. Couple two fair bits to be opposite and truncate their sum at one. Its expectation is one, while independent bits truncated at $1\le c<2$ give $(2+c)/4<1$. Sharpness for the more specific family bound remains open here.

## 4. Returning to independent draws

Give each output $s$ the mass $q(s)+e^{-b}$ before normalization. Its negative log is at most $\min(R,b)$ whenever $s=S(x)\cup S(y)$. The cross-entropy inequality applied under $\pi$ gives

$$
 U-\ln(1+2^ke^{-b})\le \mathbb E_\pi\min(R,b).
$$

Since $0\le R\le L$, we have $R^2\le(L+2b)R-L\min(R,2b)$ by splitting at $2b$. The preceding transfer gives $\mathbb E_0R^2\le B$.

Let $P$ be the orthogonal projector onto the span of the constant and the miss columns, scaled by $M$ for the probability normalization. Use inner product $\langle A,B\rangle=\mathbb E_0 AB$. Then $\|P\|^2\le k+1$. Pairing $P$ against a product with one factor in that span gives the diagonal average of the product. By linearity,

$$
 \langle P,R\rangle=L,\qquad
 \langle P,Q\rangle=\mathbb E Q(x,x),\qquad
 \|P-Q\|^2\le\kappa .
$$

Cauchy–Schwarz gives $(L-\langle Q,R\rangle)^2\le\kappa B$. Finally $QR\le tR+L(Q-t)_+$, proving (2).

The key freedom is to estimate $U$ under a different law without changing the projector or the test. Obtaining useful choices of tags and a large $U$ for every hypothetical strict counterexample is a separate problem.
