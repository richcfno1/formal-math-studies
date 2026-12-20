# Repeated blocks in square-root periods with central quotient one below the start

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Nimbran and Levrie conjectured that only the digit 2 can repeat in the square-root periods of their Theorem 5. We exhibit infinitely many other blocks. A linear identity on the four continuants of a block characterizes exactly when it works. For each repetition count, one arithmetic progression gives every admissible initial quotient and determines the radicand. We also prove a restriction on all fixed central offsets. The formal proofs use the floor and reciprocal algorithm on real square roots.

## 1. The period and the counterexample

Write $a=\lfloor\sqrt{D}\rfloor$. For a nonempty word $V$ of positive integers and an integer $k\geq1$ put $W=V^k$, using concatenation. Denote reversal by a superscript $R$. Our template is

$$\sqrt{D}=[a;\overline{W,1,a-1,1,W^R,2a}],\qquad a\geq2.\qquad (1)$$

The two entries 1 adjacent to the center are part of [1, Theorem 5, pp. 11–12]. That theorem uses a run of copies of 2. The unnumbered conjecture at the end of the proof excludes other repeated strings. The following shortest period, with $V=(1,1,3)$ and $k=2$, contradicts that exclusion.

$$\sqrt{1487}=[38;\overline{1,1,3,1,1,3,1,37,1,3,1,1,3,1,1,76}].\qquad (2)$$

The same block occurs in [1, §6] with central quotient $a$. Here the central quotient is $37=a-1$. We will obtain (2) inside a quadratic family valid for arbitrarily many copies.

**Theorem 1.** Let $S(u)$ have rows $(u,1),(1,0)$ and let $M(V)$ be the product of these matrices in word order. Write its rows as $(U,L),(R,T)$. Then (1) holds for some $k,a,D$ if and only if

$$U=L+R+T.\qquad (3)$$

When (3) holds, every $k\geq1$ admits a quadratic family with shortest period (1), with $D=a^2+d$ and $0<d<2a$. Every $V=(1,m,2m+1)$ with $m\geq1$ qualifies.

## 2. Reading a finite matrix as an infinite period

Define $F(x)=1/(x-\lfloor x\rfloor)$ and $d_i(x)=\lfloor F^i(x)\rfloor$. In the formal definitions a word $P$ of length $l>0$ is a period after the integer part if $d_{i+1}(x)=P_i$ for $0\leq i<l$ and $d_{i+1+l}(x)=d_{i+1}(x)$ for all $i\geq0$. The shortest-period condition excludes every smaller positive shift.

**Digit uniqueness.** Suppose the full digit streams of $x,y$ are equal and positive. No fractional part in the algorithm is zero, since in Lean division by zero would give a zero next digit. In particular the usual identities of real reciprocals apply at each step. The common first digit gives

$$|F(x)-F(y)|=|x-y|F(x)F(y).$$

Now $F(x)F^2(x)=d_1(x)F^2(x)+1\geq2$. The difference grows by a factor of at least four in every two steps, while all differences stay below one by equality of floors. Thus $x=y$. In particular, periodic positive digits following the integer part are equivalent to a cycle of the complete quotient $F(x)$ spelling the prescribed word.

For a word $J$, denote by $E(J,z)$ the nested fraction ending in complete quotient $z$. Set $E(\varnothing,z)=z$ and $E(uJ,z)=u+1/E(J,z)$. For positive digits and $z>1$, the algorithm reads $J$ and reaches $z$. If $M(J)$ has rows $(A,B),(B,C)$, multiplication gives

$$E(J,z)(Bz+C)=Az+B.\qquad (4)$$

Indeed the same relation with the lower-left entry in the first factor holds without symmetry by induction. Symmetry follows for a palindrome since reversal transposes the product.

Set $x=\sqrt{D}$, $a<x<a+1$ and $z=x+a$. This $z$ has digit $2a$ and next quotient $F(x)$. A cycle $J,2a$ therefore means exactly $E(J,z)=1/(x-a)$. Substitution into (4) gives

$$A(D-a^2)=2aB+C.\qquad (5)$$

Every step is reversible, as $Bz+C>0$ and $x-a>0$.

## 3. A divisibility constraint from the center

Write $H=W,1$ for the full word before the center. Let $M=M(H)$ have rows $(p,q),(r,s)$, and put $e=ps-qr$. Since each letter matrix has determinant $-1$, $e^2=1$. Multiplication by $S(1)$ adds the columns in forming the new first column. Positivity and the continuant recursion give

$$0<r<p,\qquad 0\leq s\leq r,\qquad q\leq p\leq2q.\qquad (6)$$

For example, $q$ is the upper-left entry of $M(W)$ and its upper-right entry is at most $q$. Also, a positive word of length at least two has upper-left entry strictly larger than its lower-left entry, by separating the initial letter.

Take $J=H,a-1,H^R$. Its matrix is $M S(a-1)M^{\top}$. Denote its entries as in (4), write $d=D-a^2$, and put $Z=(a-1)p+2q$. Direct multiplication yields

$$p(Ad-2aB-C)=(p^2d-2apr-r^2)Z-2e(ap+r).\qquad (7)$$

Assuming (1), the left side vanishes. As $e$ is a unit, $Z$ divides $2(ap+r)$. By (6), $ap\leq Z\leq(a+1)p$. For $a\geq2$ these bounds imply

$$Z<2(ap+r)<3Z.$$

The quotient must be two. Hence $p+r=2q$, and substitution into (7) shows that (5) reduces exactly to the pair of equations

$$p+r=2q,\qquad pd=2ar+2s-r.\qquad (8)$$

Indeed $Z=ap+r$ and $r^2+2e=p(2s-r)$. Conversely (8) forces $0<d<2a+1$ by (6), so $a<\sqrt{a^2+d}<a+1$ and (5) really gives (1). The upper estimate uses $(2a-1)r+2s\leq(2a+1)r<(2a+1)p$.

The divisibility argument works even for a single occurrence. No assumption that the digits repeat over infinitely many radicands is required.

## 4. All possible integer parameters

**Theorem 2.** Keep $H=V^k,1$ fixed and assume $p+r=2q$. Define

$$c=e q(s-q),\qquad h=2e s(s-q)+1.$$

Then all solutions with $a\geq2$ are given exactly once by

$$a=pn+c,\qquad D=(pn+c)^2+2rn+h,\qquad n\in\mathbf{Z}.\qquad (9)$$

**Proof.** The identity $qr=ps-e$ gives $ph=2cr+2s-r$, which verifies (8) for every parameter with $pn+c\geq2$. For the converse, subtract this initial solution to obtain $p(d-h)=2r(a-c)$. A direct inverse for $2r$ modulo $p$ follows from

$$2q^3r=1+p(q^2r+ps^2-2se).\qquad (10)$$

To see this, replace $2q$ on the left by $p+r$ and square $qr=ps-e$. Thus $a-c$ is divisible by $p$. The quotient $n$ is unique, and $d=2rn+h$. This proves the assertion.

**Shortest periods.** Let $B_0\geq0$ bound the digits of $W$. Replace $n$ in (9) by $n+B_0+|c|+p+2$, now taking all $n\geq0$. This ensures $a\geq B_0+p+2$ and $2a(p-r)>r$. Equation (8) gives $pd\leq(2a+1)r<2ap$, exactly the strict error bound used in [1, p. 3]. The last digit $2a$ occurs only once in the displayed word. A smaller positive period would force this same digit at an earlier position. Thus the least period has length $2k|V|+4$.

**Example.** For $V=(1,1,3)$ and $k=2$, the rows are $(73,57),(41,32)$ after adjoining 1. Thus $e=-1$, $c=1425$, $h=1601$. In (9), $n=-19$ gives $a=38$, $d=43$, and $D=1487$. Increasing $n$ gives an explicit family with the same repeated block. The first three radicands here are $1487,12446,34063$.

## 5. Why the criterion ignores the repetition count

Define the linear form $L_0(N)=N_{11}-N_{12}-N_{21}-N_{22}$ on two-by-two matrices. If $N=M(W)$ and $M=NS(1)$, then $p+r=2q$ is precisely $L_0(N)=0$. The key observation is the vanishing $L_0(I)=0$.

**Lemma.** For every nonempty positive word $V$, putting $K=M(V)$ gives integers $x_k>0,y_k$ with

$$K^k=x_kK+y_kI,\qquad k\geq1.\qquad (11)$$

Start with $x_1=1,y_1=0$. By direct multiplication, $K^2=(\mathrm{tr}\,K)K-(\det K)I$. Hence

$$x_{k+1}=x_k\mathrm{tr}\,K+y_k,\qquad y_{k+1}=-x_k\det K.$$

The first expression equals $(K^k)_{11}+x_kK_{22}$, which is positive by the continuant bounds. This proves the lemma.

**Proof of Theorem 1.** From (11),

$$L_0(M(V^k))=x_kL_0(M(V)).$$

The left side vanishes for some positive $k$ exactly when the rightmost factor vanishes, in which case it does so for every positive $k$. The necessity in §3 and construction in §4 now prove both directions. For the stated mixed examples the rows of $M(1,m,2m+1)$ are

$$((m+1)(2m+1)+1,\ m+1),\qquad (m(2m+1)+1,\ m).$$

They satisfy (3). The three-letter word is nonconstant and therefore cannot be a proper power. Its reversal also satisfies the same test by transposition.

For a singleton $(b)$ the condition is $b=2$. The conjecture thus identifies precisely the single-letter case but overlooks a family already at length three. In fact for two letters $(u,v)$ the condition reads $uv+1=u+v+1$, equivalent to $(u-1)(v-1)=1$. This gives only $(2,2)$, so length three is the first possible length of a nonconstant example.

## 6. The role of the two adjacent ones

Take any nonempty positive word $H$, with the same matrix notation as before. For a fixed integer $j$ consider the period $H,a+j,H^R,2a$. If $a\geq5+3|j|$, its occurrence implies

$$r=2q+jp,\qquad j\in\{-1,0\}.\qquad (12)$$

Indeed (7) holds with $Z=(a+j)p+2q$. Using $0<q,r\leq p$ and the stated lower bound for $a$, we again get $Z<2(ap+r)<3Z$. This forces (12), including the two allowed offsets by the entry bounds.

For $j=0$ and $H=V^k$, (11) gives $K_{21}=2K_{12}$. The equation for the purely periodic value of $V$ has coefficients $K_{21},K_{22}-K_{11},-K_{12}$. This proves the empirical necessary condition of [1, §9.1, p. 27] for families with unbounded initial quotient.

**Without the adjacent ones.** For $j=-1$, the whole $H$ cannot be $V^k$ with $k\geq2$ when $a\geq8$. Indeed $q,r$ are multiples of $x_k$, hence so is $p=2q-r$. The unit determinant forces $x_k=1$. Writing $P=K^{k-1}$, we have $r=K_{21}$ by (11), while $r=K_{21}P_{11}+K_{22}P_{21}$. Thus $K_{22}=0$, since $P_{11},P_{21}\geq1$. The determinant gives $K_{12}=K_{21}=1$. Now $p=2q-r=1$, contradicting $p=K_{11}P_{11}+K_{12}P_{21}\geq2$. Dropping the ones in (1) would even eliminate the original repeating digit 2.

**Verification.** In namespace `Center`, `classify` gives the full parameter test, `family_iff` the block criterion, `refutation` the negative answer and `small_case` the shortest period of (2). The offset results are `offset_condition`, `center_a` and `bare_impossible`. The example checks use integer arithmetic.

### Reference

[1] A. S. Nimbran and P. Levrie, [Patterns in Continued Fractions of Square Roots](https://cs.uwaterloo.ca/journals/JIS/VOL26/Nimbran/nimbran14.pdf), Journal of Integer Sequences 26 (2023), Article 23.2.8, pp. 3, 11–12, 16–18, 27.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
