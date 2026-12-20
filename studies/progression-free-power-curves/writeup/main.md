# Progression-free sequences close to power curves

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We give a negative answer to Question 11 of Saito and Yoshida. For every real exponent strictly between one and two, a translated power function can be rounded upwards to a strictly increasing sequence of positive integers containing no three-term arithmetic progression. The error is smaller in order than every positive power of the index. One infinite set supplies the rounded values for all exponents.

## 1   The question and the result

Saito and Yoshida [1, pp. 14–15] ask whether a strictly increasing positive integer sequence must contain arbitrarily long arithmetic progressions when

$$f''(x)=O(1/x^\alpha),\qquad a(n)=f(n)+O(f'(n)) \qquad (1)$$

for some $\alpha>0$ and some twice differentiable function on the positive real axis. They favor an affirmative answer and prove a special case in Appendix C. A progression here lies in the set of values. Its indices need not be equally spaced.

**Theorem 1.** Fix $1<p<2$. Choose a positive integer $k$ with $k(p-1)\geq p$ and any integer $N\geq 2^{(18k)^2}$. For $f(x)=(x+N)^p$ there is a strictly increasing sequence of positive integers satisfying (1) and, for every $\varepsilon>0$,

$$0<a(n)-f(n)=o(n^\varepsilon),\qquad a(n)-f(n)=o(f'(n)).\qquad (2)$$

If $u,v,w$ are any three values and $u+w=2v$, then $u=v=w$.

In particular, $p=3/2$, $k=3$ and $N=2^{2916}$ give a single specified example. The large shift makes the construction work from the first index.

## 2   A coloring of an initial interval

The finite question of avoiding three-term progressions while keeping gaps small arises in Graham's work [2] on two-colorings of intervals. We give a construction that can be joined across infinitely many scales. Its first ingredient is the sphere argument of Behrend [3].

Fix a scale $m\geq0$. Write $d=m+1$ and $B=2^d$. Expand each integer $0\leq q<B^d$ in exactly $d$ digits in base $B$, inserting leading zeros. For digit $q_i$ let $e_i$ be 1 if $q_i\geq B/2$ and 0 otherwise. Set

$$M(q)=\sum_{i<d}2^i e_i,\qquad E(q)=\sum_{i<d} q_i^2,\qquad C(q)=M(q)+B E(q).$$

Since $M<B$, $E\leq dB^2$ and $d+1\leq B$, we have $C(q)<B^4=2^{4d}$. The color determines both the mask $M$ and the squared length $E$.

**Lemma 2.** If $x+z=2y$ and $C(x)=C(y)=C(z)$, then $x=y=z$.

The three low digits lie in the same half of the digit interval. Thus $x_0+z_0-2y_0$ has absolute value at most $B-2$. It is divisible by $B$, hence zero. Removing the low digits leaves the same midpoint equation and equal remaining masks. Repeating gives the midpoint equation at every coordinate.

$$2E(x)+2E(z)-4E(y)=\sum_{i<d}(x_i-z_i)^2.$$

The left side vanishes. Each square is therefore zero, proving the claim. This uses all the color classes at once. In the next step we store the color in a small displacement of each integer.

## 3   Storing the color

For $0\leq t<2^{4d}$ write $t$ with $4d$ binary digits. Read exactly those digits in base three to obtain $T(t)$. Then

$$0\leq 2T(t)\leq 3^{4d}-1.\qquad (3)$$

Moreover $T(x)+T(z)=2T(y)$ forces $x=y=z$. In base three neither side involves carries. In each position the sum of two bits must equal twice the middle bit, so the three bits coincide.

Define an integer for each $0\leq q<B^d$ by

$$L_m(q)=3^{4d}q+T(C(q)).\qquad (4)$$

**Lemma 3.** At a given scale the values of $L_m$ contain no nonconstant three-term arithmetic progression.

Suppose $L_m(x)+L_m(z)=2L_m(y)$. Reducing modulo $3^{4d}$ leaves a congruence between the sum of the two outer encodings and twice the middle encoding. By (3), each side lies in the interval from zero to $3^{4d}-1$. Thus the congruence gives equality.

The binary-to-ternary property yields $C(x)=C(y)=C(z)$. Cancelling the encodings in the original equation gives $x+z=2y$. Apply Lemma 2.

**Example.** At scale $m=1$ we have $B=4$. For $q=1$ the two digits, low first, are $1,0$. The mask is zero, the energy is one and the color is four. The encoding of four is nine. Consequently $L_1(1)=6561+9=6570$.

## 4   One set for all scales

Put $W_m=3^{5(m+1)}$. We use a low ternary digit to record the scale. Define

$$P_m(q)=3^m(1+3L_m(q)),\qquad 0\leq q<2^{(m+1)^2}.$$

Let $S$ be the union of these sets of values over all $m\geq0$. The first values for $m=0$ are $1,256$. For $m=1$ they are $3,59133,118839$. The scale ranges overlap.

**Lemma 4.** The equation $u+w=2v$ in $S$ implies $u=v=w$.

Divide by the power of three corresponding to the smallest of the three scales. Each quotient is 1 modulo three at the minimum scale and zero modulo three at a larger scale. Thus the three indicators satisfy the midpoint equation modulo three. Their two sides are between zero and two, so this is an equality of integers. At least one indicator is 1, hence all are 1.

All three points now have the same scale. Cancelling the common power of three and the constant digit gives a midpoint equation for $L_m$. Lemma 3 proves the assertion.

**Lemma 5.** Each point satisfies

$$W_m q<P_m(q)<W_m(q+1).\qquad (5)$$

Indeed the coefficient of $q$ is $3^{m+1+4d}=W_m$. The remaining term is $3^m(1+3T(C(q)))$. It is positive and less than $W_m$ by (3).

The tag prevents progressions between distinct scales even if two points are very close to a scale boundary. No empty interval between the scales is required.

## 5   A point immediately to the right

For a positive integer $t$ choose the unique $m$ satisfying

$$2^{m^2}\leq t<2^{(m+1)^2}.$$

For zero use $m=0$. Define $q=\lfloor t/W_m\rfloor+1$ and $R(t)=P_m(q)$. For positive $t$ we have $q\leq t$, so the choice is legal. At zero $q=1$ is also legal. By (5),

$$t<R(t)<t+2W_m.\qquad (6)$$

**Lemma 6.** For every positive integer $k$ and $t\geq 2^{(18k)^2}$,

$$(R(t)-t)^k\leq t.\qquad (7)$$

Indeed $m\geq18k$. Since $2\cdot3^5<2^9$ and $m+1\leq2m$, we obtain

$$(2W_m)^k\leq 2^{9(m+1)k}\leq 2^{m^2}\leq t.$$

Together with (6) this proves the lemma. In particular $S$ meets every interval $(t,t+2W_m)$ at the indicated scale. The same set works for every $k$.

For a real $x\geq0$ put $A(x)=R(\lfloor x\rfloor)$. This integer exceeds $x$, since it exceeds the floor. If $x\geq 2^{(18k)^2}$, its floor also meets the threshold and (7) gives

$$0<(A(x)-x)^k\leq x.\qquad (8)$$

This argument keeps the fractional part of $x$ from increasing the error. The map $A$ need not be strictly increasing on real inputs. We will use the spacing between successive points of the power curve.

## 6   Sampling the curve

With the parameters of Theorem 1, take $a(n)=A((n+N)^p)$. Since $n+N\geq N\geq1$, (8) with $x=(n+N)^p$ gives

$$0<a(n)-f(n)\leq(n+N)^{p/k}\leq(n+N)^{p-1}.$$

For $y>0$ the inequality $(y+1)^{p-1}\geq y^{p-1}$ implies

$$y^p+y^{p-1}\leq(y+1)^p.$$

Thus $a(n)\leq f(n+1)<a(n+1)$. Every term is a positive member of $S$, so Lemma 4 excludes all nonconstant three-term progressions, even at widely separated indices.

For each $\varepsilon>0$ choose an integer $j$ with $j\varepsilon\geq4p$. Apply (8) with $j$ in place of $k$ for sufficiently large $n$. Since eventually $n+N\leq n^2$, this gives

$$0<a(n)-f(n)\leq(n+N)^{\varepsilon/4}\leq n^{\varepsilon/2}.$$

Division by $n^\varepsilon$ proves the first estimate of (2). Now $f'(n)=p(n+N)^{p-1}\geq n^{p-1}$. Taking $\varepsilon=p-1$ yields the second estimate. Finally,

$$0<f''(x)=p(p-1)(x+N)^{p-2}\leq p(p-1)/x^{2-p}$$

for $x>0$, so (1) holds with $\alpha=2-p$. This proves Theorem 1.

Appendix C of [1] assumes a correction of the form $c(n) f'(n)+O(1)$ with only finitely many possible coefficients. Our argument imposes no such condition. A coefficient tending to zero need not range over a finite set.

## 7   Formal scope and checks

**Formal statement.** In Lean 4, Curved.Net is membership in $S$. Theorem thin concerns arbitrary points of the set. The definition Contains uses an initial value and a positive common difference. Each required value has its own existentially quantified positive index.

Inputs uses differentiability of the function and its derivative on the positive axis. It measures curvature at real infinity and approximation error at integer infinity. The speed is eventually positive as required for the error scale in [1]. Theorem family proves both little-o bounds, and allPowers handles every real exponent in the open interval. Theorem refutation negates Question 11 using the explicit parameters on page one.

**Independent checks.** A separate program reads binary strings in base three. It tested 2,706 points across nine scales, then tested outputs near square boundaries in the binary logarithm through scale 80. It also computed the first 1,000 example values using

$$\lfloor(n+N)^{3/2}\rfloor=\lfloor\sqrt{(n+N)^3}\rfloor.$$

Integer comparisons checked the rounding and the next-curve bound. None of the 499,500 ordered choices of a smaller value and a larger midpoint had its reflected value in the sample. These tests are independent of the formal proofs.

### References

[1] K. Saito and Y. Yoshida. [Arithmetic Progressions in the Graphs of Slightly Curved Sequences](https://cs.uwaterloo.ca/journals/JIS/VOL22/Yoshida/yoshida4.pdf#page=14). Journal of Integer Sequences 22 (2019), 19.2.1, Question 11.

[2] R. Graham. [On the Growth of a van der Waerden-Like Function](https://fanchung.ucsd.edu/ron/papers/06_04_vdw.pdf). INTEGERS 6 (2006), A29.

[3] F. A. Behrend. [On Sets of Integers Which Contain No Three Terms in Arithmetical Progression](https://doi.org/10.1073/pnas.32.12.331). PNAS 32 (1946), 331–332.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
