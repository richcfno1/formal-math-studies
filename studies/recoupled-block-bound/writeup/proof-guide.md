# A quadratic coefficient below 0.04715

For every sequence of nonempty finite union-closed families of size $M$ with partitions into $k\to\infty$ blocks, each block meeting at most half the rows,

$$
 \limsup \frac{\log_2 M}{k^2}\le 0.04714999 < 0.04715 .
$$

This applies with $k$ equal to the number of distinct maximal occurrence columns if every element occurs in at most half the rows. Choose one representative for each maximal column and assign each other element to a maximal column containing its column. Each block has exactly its representative's hit set. The estimate is quadratic and gives no general restriction on how many maximal columns there are.

This is a **paper proof**. The finite transport inequality, its concrete predictor with fourth moment bound, and the final scalar certificate with named hypotheses are proved in Lean. The information inequalities, construction of the joint law and asymptotic passage below require mathematical review. The local stability estimate and synchronized sampling draw on the Frankl-Bridge group's *StrictRank* and *RankGapBound* notes. We give the needed arguments here. The improvement comes from using the same normalized test for both laws, keeping the entropy of the union of the prefix, and averaging over a nonuniform threshold.

## 1. One order and two bounds

Use bits throughout this guide, dividing the quantities in [the finite proof](main.md) by the appropriate powers of $\ln 2$. Let $h$ denote binary entropy, $L=\log_2 M$, $d=k+1$, $\beta=1-h(1/4)=\frac34\log_2 3-1$ and $b_0=0.1887219>\beta$. Take $k\ge1$ and $L>0$, since a single row contributes zero. The supports of two independent uniform rows are $S,T$ and their actual union row is $Z$. Write $K=H(S)$. The subscript $0$ denotes independent sampling.

Fix a most common nonempty content in each block among rows hitting it. Let $r_i$ be the unconditional probability of hitting block $i$ with different content, zero for a never-hit block. Read blocks in decreasing order of $r_i$, breaking ties arbitrarily once. Define

$$
 z_i=2S_i-1,\quad v_i=\mathbb E\operatorname{Var}(z_i\mid S_{<i}),\quad
 h_i=H(S_i\mid S_{<i}),\quad f_i=\frac{2v_i}{1+v_i},
$$

$$
 \gamma_i=(S_i,T_i),\qquad
 c_i=\beta f_i-h_i+I(\gamma_i;Z\mid \gamma_{<i}),\quad
 e=\frac{\sum_i f_i}{d},\qquad s=\frac{\sum_i c_i}{d}.
$$

Call $v_i\ge0.92$ high and the other positions low. With $t=k^{4/5}$ put

$$
 X=\frac{(L-2tk-192Lk^2/t^3)_+^2}{Ld^2},\qquad
 \eta=\frac{1+2\sqrt k+(k^{5/2}+4k^2)/L}{d}.
$$

The aim is to bound $X$ in two ways. In both the dimension factor is $d(1-e)$, since the test uses the prediction errors for this fixed order even as the pairing changes.

### Independent bound

Take the support itself as tag in Sections 2–4 of the finite proof. The residual matrix $R$ depends only on $S,T$, with $0\le R\le L$ and $\mathbb E_0R\le K$. For any fixed pair of supports the union row determines both private projections, which are conditionally independent. Their entropies dominate the two sums of chain-rule weights on private blocks. Consequently

$$
 L-H(Z\mid S=u,T=w)\le R(u,w).
$$

The left side is the conditional output divergence from the uniform law on the family. Split off the event $R>k^{3/2}$ at cost at most one bit. Its probability is at most $1/\sqrt k$ and there the conditional mutual information is at most $2k$. On the complementary event bound the mutual information by the mean divergence to that same uniform law. Thus

$$
 \begin{aligned}
 I(S,T;Z)&\le1+2\sqrt{k}+\mathbb E_0[R\mathbf1_{R\le k^{3/2}}]\\
 &\le K-\mathbb E_0 R^2/L+1+2\sqrt k+k^{5/2}/L .
 \end{aligned}
$$

Indeed $R^2/L\le R$ on the large event and $R^2/L\le k^{3/2}R/L$ elsewhere. The chain rule gives $ds=\beta de-K+I(S,T;Z)$. In the projector argument of Section 4 of the finite proof, keep $\mathbb E_0 R^2$ before replacing it by the transport budget. With the concrete coefficients of Section 2 there, the fourth moment is at most $192k^2$ and $K\le k$. Hence $Ld^2X\le d(1-e)\mathbb E_0R^2$ and

$$
 X\le(1-e)(b_0 e-s+\eta). \tag{1}
$$

The same projector argument without a correction gives $L^2\le d\mathbb E_0R^2\le dLK$, so $L/k^2$ is bounded.

## 2. What the information gap controls

Write $Y_i$ for the actual output content of block $i$, $O_i=S_i\lor T_i$, and $j_i=I(\gamma_i;Y_i\mid O_i,\gamma_{<i})$. We prove

$$
 c_i\ge0.07v_i(1-v_i)+j_i,\qquad
 v_i\ge0.92\ \Longrightarrow\quad r_i\le32c_i,\quad 1-h_i\le16c_i. \tag{2}
$$

### Loss on one bit

Write $v=v_i$ and let $x,y$ be the absence probabilities conditional on each side's own past. They are independent copies with $m=\mathbb E x\ge1/2$ and $4\mathbb E[x(1-x)]=v$. The output bit is absent with conditional probability $xy$. By data processing,

$$
 c_i-j_i\ge\beta f_i-h_i+\mathbb E h(xy).
$$

Define $G(u)=h(u)/u$ for $u>0$. Give each history weight $x/m$ relative to its probability, and let $A,B$ be independent draws of the absence probability under this weighted law. As $G$ is nonnegative and decreasing,

$$
 h_i-\mathbb E h(xy)=m\mathbb E G(A)-m^2\mathbb E G(AB)
 \le\tfrac14\mathbb E [G(A)+G(B)-G(AB)].
$$

Right minus left is $(m-1/2)((m+1/2)\mathbb E G(AB)-\mathbb E G(A))$. Expanding the logarithm gives

$$
 G(u)+G(w)-G(uw)=\frac1{\ln2}
 \sum_{n\ge1}\frac{(1-u^n)(1-w^n)}{n(n+1)} .
$$

This is concave and decreasing in each variable separately. Since $\mathbb E A=1-v/(4m)\ge1-v/2$, Jensen's inequality twice gives

$$
 h_i-\mathbb E h(xy)\le\frac{v}{8}\mathcal B(1-v/2),\qquad
 \mathcal B(u)=\frac{(1-u)\ln(1-u)+(1+u)\ln(1+u)}{u^2\ln2}.
$$

Use continuous values at the endpoints. The series for $\mathcal B$ has terms $2u^{2n-2}/(2n(2n-1)\ln2)$ for $n\ge1$, so it is convex and increasing, with $\mathcal B(1/2)=8\beta$ and $\mathcal B(1)=2$. On each quarter $[a,b]$ of $[0,1]$, the secant slope from $1/2$ gives, for $0<v<1$,

$$
 \frac{\beta f_i-v\mathcal B(1-v/2)/8}{v(1-v)}
 \ge\frac{\beta}{1+b}-
 \frac{\mathcal B(1-a/2)-8\beta}{8(1-a)}>0.07 .
$$

The endpoints follow by substitution. [The rational check](../scripts/rate.py) verifies all four margins using bounds for the logarithmic series. Also $1-h((1+u)/2)=u^2\mathcal B(|u|)/2\le u^2$, so $h_i\ge v$. At high positions $1-h_i\le16c_i$ follows. For any prefix $C$, conditioning the union bits on both input histories now gives

$$
 H(S_C)-H_0(O_C)\le\sum_{i\in C}(h_i-\mathbb E h(x_i y_i))
 \le\beta\sum_{i\in C} f_i. \tag{3}
$$

### A high position almost always has the same content when hit

Assume $v\ge0.92$. Weight a history by $w=\min(x,1-x)$. Then $\omega=\mathbb E w\ge(1-\sqrt{1-v})/2>0.35$ by Cauchy–Schwarz. Mix the conditional content laws given a hit with weights $w/\omega$ relative to the history probabilities to form $\alpha$. Histories that cannot hit have zero weight. Put $\rho=1-\max_j\alpha_j$. We claim

$$
 j_i\ge\frac{\omega^2\rho}{12\ln2}. \tag{4}
$$

If $\rho>0$, linearly extend the inclusion order on nonempty contents and take the first initial segment with $\alpha$-mass $z\ge\rho/2$. Then $z\le1-\rho/2$ by the largest atom bound. Given two histories, the inputs $10,01,11$ each have probability at least $ww'$ with $w'=\min(y,1-y)$. In the divergence expression for $j_i$, retain only whether the output lies in this initial segment and lower each of these three coefficients to $ww'$. Each divergence is nonnegative. Joint convexity under this product weighting gives

$$
 j_i\ge\omega^2\{2D(z\Vert q)+D(z'\Vert q)\}.
$$

Here $D$ is binary relative entropy in bits and $q$ is the weighted mean of the conditional segment probability given a union hit and both histories. Each single-hit mean is $z$. The double-hit mean $z'$ is at most $z^2$ since the actual union can belong to the initial segment only when both inputs do. The two weighted histories and the input contents given their histories and hits are independent across sides.

Minimizing over $q$ gives $3h((2z+z')/3)-2h(z)-h(z')$, decreasing in $z'\le z$ by concavity. Set $z'=z^2$ and use the lower bound on $-h''$ on $[z^2,z]$. This gives

$$
 \frac{j_i}{\omega^2}\ge
 \frac{(z-z^2)^2}{3\ln2\ \max_{z^2\le u\le z}u(1-u)}
 \ge\frac{\min(z,1-z)}{6\ln2}.
$$

The numerator divided by the maximum equals $z(1-z)$ for $z\le1/2$, $4z^2(1-z)^2$ up to $1/\sqrt2$, and $(1-z)/(1+z)$ thereafter. In the middle interval $4z^2(1-z)\ge1/2$ by checking the endpoints and the interior maximum. This proves (4), which is immediate for $\rho=0$.

For every history $1-x\le\frac43 w+\frac{49}{24}(1-2x)^2$. For $x\le1/2$ the difference is $(14x-5)^2/24$ and the other half is immediate. Use the largest atom of $\alpha$ as a candidate content, multiply by its conditional probability of exception given a hit, and average. The most common content minimizes the unconditional exception rate, so

$$
 r_i\le\tfrac43\omega\rho+\tfrac{49}{24}(1-v)
 \le \frac{16\ln2}{\omega}j_i+\tfrac{49}{24}(1-v)\le32c_i.
$$

The last inequality uses $16\ln2<32\cdot0.35$ and $49/24<32\cdot0.07\cdot0.92$. This finishes (2).

## 3. A joint law for each cut

Fix $u\ge0$, let $C=\{i:r_i>u\}$ be the prefix and partition its complement into high positions $D$ and low positions $N$. Let $J$ be the set of suffix exceptions in the first row, with $J'$ defined on the second row. Choose tag $(S,J)$, with entropy $H_*=K+H(J\mid S)\le2k$, and active set $C\cup J$. Off the active set, the tag fixes the block content to be empty or the selected most common value. Write $A=(S_C,J)$, $B=(T_C,J')$ and $W=C\cup J\cup J'$.

1. Sample $A,B$ independently. Given these data draw $S_W,T_W$ independently using the corresponding one-sided conditional distributions. Call the resulting information $V=(A,B,S_W,T_W)$.
2. Read $D\setminus W$ in the fixed order. At each position calculate the two hit probabilities given each side's own data and its own previously generated bits. Compare both with the same fresh uniform number.
3. Complete each support from its own conditional law, independently given the data so far. Then draw the rows from their respective conditional laws given their tags.

Given $V$, each side retains its original conditional law. Inductively, even conditional on both pasts a new bit has its prescribed one-sided probability. Step 1 has exactly the independent distribution of $V$. In particular the first whole row together with $J'$ and $T_{C\cup J}$ has its independent law, and likewise after swapping sides. This is admissibility. All transition probabilities are rational since the coupled Bernoulli step uses minima and differences of rational probabilities. Clearing denominators gives a common finite uniform space.

Let $U_\pi$ be the **unconditional** entropy of the union support under this law. Its prefix still has the independent distribution. Read the union on $D$ given $V$ and reveal both sides' earlier bits as additional conditioning. At a fresh position with hit probabilities $p,q$, the entropy contributed is $h(\max(p,q))\ge h(p)+h(q)-1$. At positions already known in $D\cap W$ no unit needs to be subtracted. Thus

$$
 U_\pi\ge H_0(O_C)+H(S_D\mid V)+H(T_D\mid V)-|D|+\mathbb E|D\cap W|.
$$

Given $A$, the bits on $C\cup J$ are known. The opposite label is independent and the opposite initial bits provide no further information given both labels and one's own initial bits. Consequently

$$
 \begin{aligned}
 H(S_D\mid V)&\ge H(S_D\mid A)-\mathbb E|J'\setminus J|\\
 &\ge \sum_{i\in D}h_i-I(S;J\mid S_C)-\mathbb E|J'\setminus J|.
 \end{aligned}
$$

The second step uses the prefix property. Apply (3), sum the two symmetric losses and use $H(J\mid S)+2I(S;J\mid S_C)\le2H(J)$. Independence of $J,J'$ gives

$$
 \begin{aligned}
 H_*-U_\pi\le{}&\sum_{i\in C}\beta f_i+\sum_{i\in D}(1-h_i)+\sum_{i\in N}h_i\\
 &+2\sum_{i\notin C}h(r_i)+2\sum_{i\in N}r_i(1-r_i)-\sum_{i\in D}r_i^2 .
 \end{aligned} \tag{5}
$$

Indeed $2r(1-r)-(2r-r^2)=-r^2$ on $D$. We use the weaker upper bound $\sum_{i\notin C}(2h(r_i)+2r_i)$ for the entire second line.

Use the concrete transport theorem with budget $k$ bits, the original order and the same $t$. Its independent fourth moment bound still applies. Since $H_*\le2k$,

$$
 Ld^2X\le d(1-e)\{(L+2k)H_*-L(U_\pi-1)\},
 \qquad X\le(1-e)((H_*-U_\pi)/d+\eta). \tag{6}
$$

## 4. The threshold and the finite certificate

For every $q\in[0,1]$ and real $\lambda$, binary relative entropy gives $h(q)\le\lambda q+\log_2(1+2^{-\lambda})$. Using $\lambda=8$ gives $2h(r)+2r\le y(r)=18r+0.0114$. Average (6) over a nonnegative threshold with survival probability

$$
 p(r)=\Pr(u\ge r)=\min(1,0.064/y(r)).
$$

It is decreasing from one to zero. Only finitely many different cuts occur. The contribution of position $i$ to the resulting upper bound for (5) is at most

$$
 P_i=(1-p(r_i))b_0 f_i+p(r_i)\big(g_i+y(r_i)\big),
 \qquad
 g_i=\begin{cases}1-h_i&\text{high},\\ h_i&\text{low}.\end{cases}
$$

Average over the $k$ positions plus one dummy low position with $c=f=h=r=0$ to implement the denominator $d$. Its extra cost $0.0114$ can only increase the bound. With bars denoting these averages,

$$
 X\le(1-e)(\overline P+\eta). \tag{7}
$$

At a low position, (2) gives $c_i\ge0.0056v_i$, hence $f_i\le2c_i/0.0056$. Also $\max(b_0f_i,h_i)\le358c_i+0.000023$. For the entropy part, $358c_i\ge1$ if $v_i\ge1/2$. Otherwise Jensen and $\min(x,1-x)\le2x(1-x)$ give $h_i\le h(v_i/2)\le8v_i+0.000023$ using $\lambda=16$. Now $c_i\ge0.035v_i$. Thus $P_i\le358c_i+0.064023$.

At a high position $f_i\ge23/24$. By (2),

$$
 P_i\le16c_i+(1-p(r_i))0.189+p(r_i)y(r_i)
 \le16c_i+0.0114+25r_i
 \le816c_i+0.0114.
$$

When $p=1$ the middle inequality uses $18r\le25r$. Otherwise multiplying through by $y$ reduces it to $-450r^2+4.0638r-0.00934176\le0$ by completing the square.

These are the inputs to `aggregate_rate` in [RateCertificate.lean](../lean/RateCertificate.lean). To see the final comparison, put $q=X-\eta$. By (1) and (7), $q\le(1-e)(b_0 e-s)$ and $q\le(1-e)\overline P$. Suppose $q\ge0.04714999$. The first inequality gives $0.487<e<0.513$ by bounding $e(1-e)$, and $s<0.000061$ since the maximum of $(1-e)(b_0 e-0.000061)$ is below $0.04714999$. The low fraction is at most $1-e+2s/0.0056<0.535$ and the high fraction at most $24e/23<0.536$. Hence

$$
 \overline P\le816s+0.535\cdot0.064023+0.536\cdot0.0114<0.09014,
 \qquad q\le0.513\cdot0.09014<0.04714999,
$$

a contradiction. The proof uses the same $e$ and $s$ before and after averaging.

Finally, a positive limit superior of $L/k^2$ is attained along a subsequence bounded away from zero. On it $\eta\to0$, $2tk/L\to0$ and $192k^2/t^3\to0$, so $X-L/k^2\to0$. The strict finite bound $X-\eta<0.04714999$ proves the stated non-strict asymptotic bound. The zero limit case is immediate.

The [pairing test](../scripts/check_pair.py) checks both views exactly on selected finite laws and compares the entropy estimate numerically. The examples need no union closure because they test only the sampling step. They do not establish the general theorem.

## Appendix. Why private weights alone do not suffice

This paper example explains why Section 2 uses the **contents** of the actual union. Keep a union-closed set of supports on $k$ positions. Give each support $s$ a positive integer multiplicity $n_s$, total $M$, with $2\sum_{s\ni i} n_s<M$ at every position. Keep only nonnegative weights $w_s$ supported on $s$ with

$$
 w_s(s)=\log_2 n_s,\qquad
 w_s(s\setminus t)+w_t(t\setminus s)\le\log_2 n_{s\cup t}, \tag{A1}
$$

where $w_s(B)$ sums the weights on $B$. This stores the private projection inequality without requiring any tables of internal contents. We construct such data with $(\log_2 M)/k^2\to\beta/4=0.0471804688\ldots$. This exceeds the bound above for actual families and so precludes a realization by actual families for all sufficiently large parameters.

### Structural positions

Use primes $p\equiv3\bmod4$ tending to infinity, starting at $p\ge19$. Infinitude follows by taking a prime divisor congruent to $3\bmod4$ of four times a putative finite product minus one. Set $m=2p$. Write $i\to j$ for a nonzero square difference $j-i$ in $\mathbb F_p$. For the quadratic character $\chi$ put $C_{ij}=\chi(j-i)$. Then $C$ is skew, has zero row sums and $CC^\top=pI-J$ with $J$ all ones. Indeed the off-diagonal sum reduces to $\sum_t\chi(t(t-1))=-1$ since $y^2=t(t-1)$ is equivalent to $(2t-1+2y)(2t-1-2y)=1$, with $p-1$ solutions. Each pair of distinct points has $(p-3)/4$ common out-neighbors by expanding the product of their two adjacency indicators.

On $V=\mathbb F_p\times\{0,1\}$ form a base template for each $a=(i,b)$,

$$
 H_a=\{a\}\cup(N^+(i)\times\{0,1\}).
$$

Each template contains $p$ points and each point lies in $p$ templates. Put weight $p/(m-1)$ on $a$, $1/(m-1)$ on each other point of $H_a$, zero elsewhere. These weights $u_a$ have row and column sums one. For distinct $a,a'$,

$$
 u_a(H_{a'})+u_{a'}(H_a)=\frac{m-2}{m-1}. \tag{A2}
$$

In the numerator, equal first coordinates give $2(p-1)$. Different first coordinates give $p-3$ from common out-neighbors plus $p+1$ from the directed edge between them.

### Making every frequency strict

Add a correction template containing $D=\{(i,0):i\ne0\}$ and all auxiliary positions to be specified, with its unit weight entirely on the auxiliary positions. A base template may acquire auxiliary positions without changing its own weights. To ensure at least the overlap in (A2) with the correction template, its auxiliary set needs weight at least $r_a=(m-2)/(m-1)-u_a(D)$. The column sums give

$$
 \frac1m\sum_a r_a=\frac12-\frac1{m(m-1)}.
$$

In fact $(m-1)u_a(D)=p\mathbf1_{a\in D}+(p-1)/2-\mathbf1_{i\to0}$, so $1/5\le r_a\le4/5$.

Choose the least $\ell$ with $N=16(2^\ell-1)\ge m^3$. Layer $j=0,\ldots,\ell-1$ contains 16 auxiliary positions of weight $2^j/N$ each for the correction template. For base $a$ let $\xi=\lceil Nr_a\rceil/N$. With a common uniform $\theta\in[0,1)$ put

$$
 R_j=\lfloor16\xi(2^{\ell-j}-1)+\theta\rfloor,\qquad c_j=R_j-2R_{j+1}.
$$

Here $R_0=N\xi$, $R_\ell=0$, $\mathbb E c_j=16\xi$ and $|c_j-16\xi|<3$, so $0\le c_j\le16$. Choose $c_j$ consecutive positions cyclically in each layer starting at the same independent uniform offset modulo 16. Every position has hit probability $\xi$ and each sample has weight $\sum_j c_j2^j/N=\xi$ by telescoping. The rounding has finite support. Under a uniform choice of base, auxiliary hit rates are at most $1/2-1/(2m^2)$.

Write $A_{av}=\mathbf1_{v\in H_a}$. The vector

$$
 q_{(i,b)}=C_{i0}/(2p)+\mathbf1_{i\ne0}(b-1/2)
$$

has sum zero, entries of absolute value less than one, and $A^\top q=((p-1)/m)\mathbf1-\mathbf1_D$. Indeed $A^\top$ fixes the antisymmetric part within each pair and acts by $J-C$ on the pair-constant part. Use $C^2=J-pI$ and $JC=0$ on the latter. Give the correction template mass $\epsilon=m^{-6}$ and base $a$ mass $(1-\epsilon)/m+\epsilon q_a$, split among its auxiliary choices as above. The resulting distribution $\pi$ has structural hit rates $1/2-\epsilon/m$ and auxiliary rates increased by at most $(m+1)\epsilon$, still below half.

### Closure and multiplicities

Take all nonempty unions of templates to obtain $\mathcal H$. For each $H$ use the weights $u_H$ of one constituent template. Any two such supports have total private weight at most $1+1/(m-1)$ by (A2) and the construction, since enlarging the partner's set only decreases the private contribution.

We have $|\mathcal H|\le2^{O(\sqrt m\log m)}$. Let $E$ be the set of first coordinates of the bases in a union, and $B$ those not covered by their out-neighbors. If $|E|\le\sqrt p$, list at most $2\sqrt p$ distinct base indices. Otherwise

$$
 |E||B|-|E\cap B|=-\mathbf1_E^\top C\mathbf1_B\le\sqrt{p|E||B|},
$$

so $|B|\le(\sqrt p+1)^2/\sqrt p$. List the omitted structural positions instead. One extra bit for the correction template and $16\ell$ auxiliary bits suffice in either case.

Use $m$ further positions and take the product of $\mathcal H$ with all subsets $T$ of these positions of size at least $m/2-1$. This support is union-closed. Let $P$ be $\pi$ times the independent uniform law at size exactly $m/2-1$. The new positions have hit rate $1/2-1/m$. Put $E_m=\lceil m^{3/4}\rceil$, $L_0=\lfloor(\beta m-4E_m)(m-1)\rfloor$, $s=|T|/m$ and

$$
 n(H,T)=\left\lceil 2^{L_0-mh(s)-E_m}\right\rceil+
 \left\lfloor 2^{L_0}P(H,T)\right\rfloor .
$$

Using $\binom mj\le2^{mh(j/m)}$, the first summands total at most $2^{L_0}|\mathcal H|((m+1)2^{-E_m}+2^{m-L_0})$. The total flooring error is at most $|\mathcal H|2^m$. Thus $M/2^{L_0}=1+o(m^{-10})$ and the normalized multiplicities are within $o(m^{-10})$ of $P$ in total variation, preserving the strict frequency margins. Uniformly,

$$
 |\log_2 n(H,T)-(L_0-mh(s))|\le E_m. \tag{A3}
$$

The lower estimate follows from the ceiling. For the upper one use $\binom m{m/2-1}\ge2^m/(2(m+1))$, so the ratio to $2^{L_0-mh(s)}$ is at most $2^{-E_m}+2^{m-L_0}+2(m+1)\le2^{E_m}$ for large $m$.

### All support pairs

Put $\alpha=(\log_2 3)/2$. Give each position of $T$ weight $\alpha$ and distribute the nonnegative remainder $\log_2 n(H,T)-\alpha|T|$ by $u_H$. For a pair, let $s,t,u$ be the densities on the new positions of the two supports and their union. Let $r$ be the first private fraction under $u_H$. The other is at most $1-r+1/(m-1)$. There are $m(2u-s-t)$ private new positions. By (A3) the excess of the left side over the right side of the inequality in (A1) is at most

$$
 \frac{L_0+E_m}{m-1}+2E_m+
 m\left[b(u)-r(b(s)+\alpha t)-(1-r)(b(t)+\alpha s)\right],\qquad
 b(x)=h(x)+2\alpha x. \tag{A4}
$$

The bracket is affine in $r$, so by symmetry it suffices to take $r=1$. Let $a=1/2-1/m$. On $a\le s\le u$, concavity gives $b(s)\ge\min(b(a),b(u))$. The maximum of $b$ is $2$ at $3/4$, and $h(a)\ge2a$. The bracket is thus at most $\max(-\alpha a,2-(2+3\alpha)a)=-\beta+(2+3\alpha)/m$, since $\beta=3\alpha/2-1$. Substituting in (A4) gives at most $-2E_m+E_m/(m-1)+2+3\alpha<0$ for large $m$. This covers all pairs including added unions. Now $k=2m+16\ell$ and $\log_2 M=L_0+o(1)$ give the asserted rate.

[Finite checks](../scripts/check_relaxation.py) test the overlaps, rounding distributions, margins and last scalar estimate for eight primes by integer and rational arithmetic. They do not enumerate the full closure or the multiplicities.
