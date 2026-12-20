# Asymptotic expansions and Gaussian moments for zigzag knight bridges

**Overview.** Choose uniformly from the grand zigzag knight paths ending at $(n,0)$. Baril, Hassler, Kirgizov and Ramírez obtained a linear asymptotic for the mean step count at even sizes. We prove their Conjecture 3.1 for unrestricted sizes and compute the constant correction. Two neighbouring counts satisfy a polynomial identity that remains valid at the ends of the support. Summation of this identity gives expansions to every fixed order and a recurrence for the limiting moments of the fluctuations.

## 1. The step count at fixed horizontal size

A path starts at the origin. The steps are $(1,\pm2)$ and $(2,\pm1)$. Vertical signs alternate, with either sign allowed first. The path may cross the axis. Write $I$ for its number of steps and $\mathbb{E}_n$ for uniform expectation subject to the endpoint $(n,0)$. Set

$$q=\frac{1}{\sqrt{5}},\qquad \alpha=\frac{1+q}{2},\qquad \beta=q-\frac{3}{10}.$$

**Theorem 1.** As $n$ tends to infinity through the integers,

$$\mathbb{E}_n I=\alpha n+\beta+O(n^{-1}),\qquad \frac{\mathrm{Var}_n I}{n}\longrightarrow q^3.$$

The mean formula answers [Conjecture 3.1 on p. 11](https://ecajournal.haifa.ac.il/Volume2025/ECA2025_S2A6.pdf#page=11), since $\alpha=(1+\sqrt{5})/(2\sqrt{5})$. The same page proves the leading term at size $2n$ in Theorem 3.4. The new issue is the odd subsequence. The finite argument below treats both parities together.

In addition, every moment of $I/n$ has a full expansion in reciprocal powers of $n$ on each parity class. Every moment of $(I-\alpha n)/\sqrt{n}$ tends to the corresponding centred Gaussian moment of variance $q^3$. We prove the expansions in Section 4 and the fluctuation result in Sections 6–7.

## 2. Counting the actual paths

Number the steps from zero. For $i$ steps let $a=\lceil i/2\rceil$ and $b=\lfloor i/2\rfloor$. Record the first sign, followed by two subsets of the $a$ even and $b$ odd positions. A marked position has horizontal increment two. The decoding is unique, since a sign and a horizontal increment specify one of the four moves.

If the two subsets have cardinalities $X,Y$, the endpoint has horizontal coordinate $i+X+Y$ and vertical coordinate $\pm(2a-X-2b+Y)$. The latter sign depends only on the starting direction. Thus $i$ and $n$ have the same parity, say $z$, and

$$X=(n-i)/2+z,\qquad Y=(n-i)/2-z.$$

Taking out-of-range binomial coefficients to be zero gives the count for $i>0$ of the required parity,

$$W_i=2\binom{a}{X}\binom{b}{Y}.\qquad (1)$$

On the other parity take $W_i=0$. This is the axis specialization of [Theorem 3.3, p. 10](https://ecajournal.haifa.ac.il/Volume2025/ECA2025_S2A6.pdf#page=10) in the original paper. We have derived it to keep track of both signs and all boundary terms.

The empty path occurs once at size zero. Sizes one and three give no path. At even positive size, $i=n$ with no marked positions works. At odd size $n\geq5$, take $i=n-2$ and mark two even positions. Henceforth take $n\geq5$. Then (1) applies also at $i=0$ of matching parity with value zero.

For example, at size nine there are four paths of five steps and twelve of seven steps. Thus the mean is $13/2$. This illustrates the weighting by the number of paths for each step count.

Write $S=\sum_{i=0}^{n}W_i$. The uniform law gives mass $W_i/S$ to $i$. All its mass lies in $n/2\leq i\leq n$, since each move advances one or two units.

## 3. An exact shift by two steps

Put $x_i=(2i-n)/n$, $y=1/n$, and $z=n\bmod 2$. On the support we have $0\leq x_i\leq1$. At fixed $n$ write $\langle f\rangle=\mathbb{E}_n f(x_I,y,z)$. Define two polynomials in $x,y,z$ by

$$U=\frac{((1+x+4y)^2-4z^2y^2)((1-x)^2-16z^2y^2)}{16},$$

$$D=(x^2-z^2y^2)((x-2y)^2-z^2y^2).$$

**Lemma 2.** For every $i\geq0$,

$$W_i U(x_i,y,z)=W_{i+2} D(x_{i+2},y,z).\qquad (2)$$

**Proof.** Increasing $i$ by two increases $a,b$ by one and decreases $X,Y$ by one. For all integers $k$ and $m\geq0$,

$$\binom{m}{k}(m+1)k=\binom{m+1}{k-1}(m-k+2)(m-k+1).$$

This follows by factorial cancellation inside the range. At $k=0,m+1,m+2$ a zero factor supplies the boundary equality. Beyond those cases both sides vanish. Apply it twice in (1). The multiplier on the left is $(a+1)X(b+1)Y$. On the right it is the product of $u(u-1)$ over the two new short-step counts $u$. Multiplying by $16/n^4$ gives $U,D$ at the specified points. Opposite-parity weights vanish on both sides.

Since $W_0=W_1=W_{n+1}=W_{n+2}=0$, multiplying (2) by $h(x_{i+2},y,z)$ and summing gives, with $h^+(x,y,z)=h(x+4y,y,z)$,

$$\langle Dh-Uh^+\rangle=0.\qquad (3)$$

We only use functions defined for nonnegative $x,y$ in (3). Terms of weight zero can always be assigned arbitrary values.

## 4. Expansion by repeated reduction

The polynomial at $y=0$ factors as $(5x^2-1)(3x^2+1)/16$. Thus

$$D-U=(x-q)L(x)+yG(x,y,z),\qquad L(x)=\frac{5(x+q)(3x^2+1)}{16},$$

where $G$ is polynomial and $G(x,0,z)=-4x^3-(1+x)(1-x)^2/2$. In particular $L(x)\geq5q/16$ on the nonnegative half-line.

Let the test functions form the real algebra generated by $x,y,z$ and the functions $1/L(x+ky)$ for real $k\geq0$. Each is bounded on the unit cube. Each belongs to this algebra after the shift $x\mapsto x+4y$.

**Lemma 3.** For each test function $f$, there are test functions $A,B,d$ such that, writing $h=A/L$,

$$f=f(q,0,z)+(x-q)A+yB,\qquad h^+=h+4yd.$$

Indeed, subtraction of values at the two arguments obeys the product rule for differences. Constants and variables are immediate. For reciprocals use

$$\frac{1}{L(u+v)}-\frac{1}{L(u)}=\frac{-v\,\ell(u,v)}{L(u+v)L(u)},$$

where $\ell(u,v)$ is the polynomial divided difference of $L$. Use $u=q$, $v=x-q+ky$ for the first identity and $u=x+ky$, $v=4y$ for the second. Each resulting denominator is allowed and positive.

Substitute these expressions into (3). We obtain the exact reduction

$$\langle f\rangle=f(q,0,z)+y\langle B+4Ud-Gh\rangle.\qquad (4)$$

The function inside the last brackets belongs to the same algebra. Choose a reduction at every step and call the successive functions $f_0=f,f_1,f_2,\ldots$. Then

$$\langle f\rangle=\sum_{j=0}^{k-1} y^j f_j(q,0,z)+y^k\langle f_k\rangle.\qquad (5)$$

For fixed $k$ the last expectation is bounded independently of $n$. Taking $f=((x+1)/2)^m$ proves the asserted expansions of the raw moments.

## 5. The correction shared by the two parities

We now compute the first two coefficients for the mean. In (4) take $f=x$, $A=1$, $B=0$. Put $J=1/L$ and let $d_J$ be the shifted divided difference defined by $J^+-J=4yd_J$, extended algebraically at $y=0$. Equation (4) gives

$$\langle x\rangle=q+y\langle R\rangle,\qquad R=4U d_J-GJ.$$

As $I=n(1+x_I)/2$, this yields an exact identity for the difference from the proposed main term,

$$\mathbb{E}_n I-\alpha n=\frac{1}{2}\langle R\rangle.\qquad (6)$$

At $x=q,y=0$ the ingredients simplify to

$$L(q)=q,\quad L'(q)=5/4,\quad d_J(q,0,z)=-\frac{5}{4q^2},$$

$$U(q,0,z)=q^4,\qquad G(q,0,z)=-\frac{2+2q}{5}.$$

Consequently $R(q,0,z)=-1+(2+2q)/(5q)=2q-3/5$. Applying (4) once to $R$ and bounding its successor proves

$$\left|\mathbb{E}_n I-(\alpha n+\beta)\right|\leq C/n\qquad(n\geq5).$$

In particular the ratio to $\alpha n$ tends to one. The issue of parity can be seen directly in $D$ and $U$. Their dependence on $z$ only starts at order $y^2$, so the first correction cannot distinguish the two parities. Later terms can.

For the variance and higher centred moments, simply knowing that each raw moment has an expansion would leave some cancellations to check. The next section works directly with the fluctuations.

## 6. An identity for the fluctuations

Set $\sigma=n^{-1/2}$ and $w=\sqrt{n}(x-q)/2$, so $w(x_I)=(I-\alpha n)/\sqrt{n}$. Under the shift in (3), $w^+=w+2\sigma$. For a test function $f$ put

$$M_m(f)=\langle w^m f\rangle,\quad h=f/L,\quad h^+=h+4yd,$$

$$P=4Ud-Gh,\qquad Q=U h^+.$$

Both $P$ and $Q$ are test functions. For every nonnegative $m$ we claim

$$M_{m+1}(f)=\frac{\sigma}{2} M_m(P)+\sum_{j=0}^{m-1}\binom{m}{j}(2\sigma)^{m-1-j} M_j(Q).\qquad (7)$$

An empty sum is zero. To prove (7), multiply $(x-q)f=(D-U)h-yGh$ by $\sqrt{n}\,w^m/2$. In the expectation of the term containing $D$, use (3) with $w^m h$. The difference produced after the shift is

$$(w+2\sigma)^m h^+-w^m h=4y w^m d+((w+2\sigma)^m-w^m)h^+.$$

The first term and the term in $G$ produce $\sigma M_m(P)/2$. The binomial theorem applied to the second term gives the sum in (7), since $\sqrt{n}/2=1/(2\sigma)$.

For example, at $m=2$ formula (7) reads

$M_3(f)=\frac{\sigma}{2}M_2(P)+2\sigma M_0(Q)+2M_1(Q).$

Here the first two terms disappear once boundedness has been proved. The last term involves a first moment with a different test function, which explains why we retain the weight $f$ throughout the argument.

At the expansion point we have $Q(q,0,z)=q^3f(q,0,z)$. When passing to a limit, the highest term in the sum has no factor of $\sigma$ and every other term carries a positive power. The induction on the next page verifies that all the lower moments used in this reasoning are bounded.

## 7. Gaussian moment limits

Define $g_0=1$, $g_1=0$ and $g_{m+2}=(m+1)q^3g_m$. These are the moments of the centred Gaussian with variance $q^3$. Indeed the odd moments vanish by symmetry, and integration by parts against the Gaussian density gives the displayed two-step recurrence.

**Theorem 4.** Along either fixed parity $z$, for each integer $m\geq0$ and every test function $f$,

$$M_m(f)\longrightarrow g_m f(q,0,z).$$

**Proof.** The case $m=0$ follows from (4) and boundedness of the successor. Assume the statement up to order $m$, for all test functions. The first term in (7) tends to zero by the induction hypothesis applied to $P$. For $m=0$ this proves the first-moment limit. For $m\geq1$ the terms $j<m-1$ tend to zero by the hypothesis applied to $Q$. The last term tends to

$$m g_{m-1}Q(q,0,z)=m q^3 g_{m-1} f(q,0,z)=g_{m+1}f(q,0,z).$$

This completes the induction. Taking $f=1$ gives the same limit on both subsequences, hence convergence through all sizes. In particular,

$$\frac{\mathrm{Var}_n I}{n}=M_2(1)-M_1(1)^2\longrightarrow q^3.$$

This proves the variance assertion of Theorem 1. The centring $\alpha n$ uses only the leading term. Subtracting the actual mean changes the scaled variable by a quantity tending to zero by (6), so the binomial formula gives the same limiting moments.

The formal result states convergence to the numerical recurrence $g_m$. The identification with the Gaussian moments by integration by parts is explanatory. No theorem about convergence in distribution is needed for the conjecture.

## 8. Verification and scope

The Lean module `Physical` counts arrays of the actual four moves. Its membership theorem `walks_mem` checks the original alternation and endpoint conditions using the unique coding in `path_iff`. The formal conjecture `Zigzag.conjecture_by_paths` states that the ratio of the mean computed from those cardinalities to $\alpha n$ tends to one. Division at an empty size is immaterial to this limit.

The formal proofs also give `moment_orders`, `mean_correction`, `gaussian_moments` and `variance_limit`. The distributional calculations use finite sums. An independent dynamic program in `scripts/check.py` appends legal moves while tracking the endpoint and the previous vertical increment. All counts by step number agree with (1) through size 96. The following values use exact counts with rounded decimal output.

| Size | Mean minus main term | Variance / size |
|---|---|---|
| 99 | 0.128099 | 0.090634 |
| 100 | 0.147981 | 0.090851 |
| 3999 | 0.146738 | 0.089477 |
| 4000 | 0.147233 | 0.089477 |
| Limit | 0.147214 | 0.089443 |

Searches through 19 December 2026 using the title, DOI, preprint number and terms for odd-size step counts found no earlier all-size proof. The published formula and even-size result are prior work. One citation counted by OpenAlex could not be identified in the available lookup. The search cannot establish priority.

### Source and reproducibility

J.-L. Baril, N. Hassler, S. Kirgizov and J. L. Ramírez, [Grand Zigzag Knight’s Paths](https://doi.org/10.54550/ECA2025V5S1R6), Enumerative Combinatorics and Applications 5:1 (2025), S2R6. Definitions 1.1–1.2, Theorems 3.3–3.4, Corollary 3.5 and Conjecture 3.1. Also [arXiv:2402.04851](https://arxiv.org/abs/2402.04851).

The [reproduction instructions](../README.md#reproduction) cover the formal verification and audit.
