# Ledin’s summation problem and the Bernoulli coefficient matrix

*Technical note accompanying the Lean formalization.*

**Result.** We prove the five linked conjectures of Shannon and Ollerton on a weighted Fibonacci sum. A polynomial difference operator gives the two coefficient families simultaneously and explains the appearance of the Faulhaber coefficients. We justify the identification of coefficients from the original summation law. We also determine the inverse of every finite principal truncation of the coefficient matrix and prove its integrality.

## 1. The defining equations

Use $F_0=0$, $F_1=1$ and $F_{n+2}=F_{n+1}+F_n$. For nonnegative $m,n$, put $S(m,n)=\sum_{i=1}^n i^m F_i$. Ledin’s form, as recorded in [1, equations (2.1) and (2.2)], is

$$S(m,n)=U_m(n)F_n+V_m(n)F_{n+1}+c_m, \qquad (1)$$

$$U_m(x)=\sum_{j=0}^m(-1)^j\binom{m}{j}M_j x^{m-j},\qquad (2)$$

with $V_m$ given by the same expression using $N_j$. Thus $M_j,N_j$ are the two sequences called $M_{1,j},M_{2,j}$ in [1].

**Theorem 1.** Exactly one triple of rational sequences $M,N,c$ satisfies (1)–(2). The sequences are integer valued and satisfy all five recurrences of [1, Section 6]. The matrix used there has an integral inverse in every size, given in Section 7 below.

## 2. The five recurrences

Let $p_m(x)$ denote the polynomial agreeing with $\sum_{i=1}^n i^m$ at $x=n$. Write $b_{m,j}$ here for the entry denoted by $b_{m+1,j}$ in [1]. It is the coefficient of $x^j$ in $p_m(x+1)+x^m$. We verify the special entries of this description in Section 3. For any family $W$ write

$$[W]_m=\sum_{j=0}^m b_{m,j} W_j.$$

The initial data are $c_0=-1$ and $M_0=N_0=U_0=V_0=1$. The first three conjectures assert the identities

$$c_{m+1}=-(m+1)[c]_m, \qquad (3)$$

$$U_{m+1}(x)=(m+1)(p_m(x+1)-[U]_m(x)), \qquad (4)$$

$$V_{m+1}(x)=(m+1)(p_m(x)-[V]_m(x)). \qquad (5)$$

Set $M'_j=(-1)^j M_j$ and $N'_j=(-1)^j N_j$. The remaining two conjectures assert

$$M_{m+1}=(-1)^m(m+1)([M']_m-1), \qquad (6)$$

$$N_{m+1}=(-1)^m(m+1)[N']_m. \qquad (7)$$

Adegoke [2] listed the conjectures among directions for further study. Dresden [3] reported checking the last one up to index 1000. We will derive them together using the same operator.

## 3. The difference operator

On rational polynomials put

$$Df(x)=f(x+1)+f(x)-f(x-1). \qquad (8)$$

This linear map preserves the leading coefficient and degree of every nonzero polynomial. In particular it is injective. The identity $p_m(x)-p_m(x-1)=x^m$ follows by evaluation at positive integers. Consequently

$$Dp_m(x)=p_m(x+1)+x^m=\sum_{j=0}^m b_{m,j}x^j+\frac{x^{m+1}}{m+1}. \qquad (9)$$

For precision, take $B_i^+$ to be the Bernoulli numbers with $B_1^+=1/2$. Faulhaber’s formula gives $p_m(x)=\sum_{r=0}^{m+1}a_{m,r}x^r$, where $a_{m,0}=0$ and

$$a_{m,r}=\binom{m+1}{r} B^+_{m+1-r}/(m+1)\quad(r>0).$$

Thus for $j\leq m$ we have

$$b_{m,j}=\sum_{r=j}^{m+1}\binom{r}{j}a_{m,r}+\mathbf{1}_{j=m}. \qquad (10)$$

When $j=m>0$ the two terms in the sum are $1/2$ and 1, giving $5/2$ after the correction. When $m=j=0$ the result is 2. This recovers the exact conventions of [1, Section 5].

Finally $D1=1$. Equation (9) puts each next monomial in the image by induction. Hence $D$ is bijective.

## 4. Constructing the two polynomials

Define

$$V_m=D^{-1}x^m,\quad U_m(x)=V_m(x+1),\quad c_m=-V_m(0). \qquad (11)$$

For any polynomial $g$, the expression $g(n+1)F_n+g(n)F_{n+1}$ has forward difference $Dg(n+1)F_{n+1}$ by the Fibonacci recurrence. Its initial value is $g(0)$. Summation with $g=V_m$ proves (1).

Since differentiation commutes with translation, it commutes with $D$ and with $D^{-1}$. Therefore both families $T=U,V$ satisfy

$$T_0=1,\qquad T'_{m+1}=(m+1)T_m.$$

By differentiating $j$ times and evaluating at zero we obtain

$$[x^j]T_m=\binom{m}{j}T_{m-j}(0)\qquad(0\leq j\leq m). \qquad (12)$$

In particular both are monic of degree $m$. With $M_j=(-1)^jU_j(0)$ and $N_j=(-1)^jV_j(0)$, reversing the order in (12) gives precisely (2) and its companion. This establishes existence with the required coefficient law.

This construction also works for an arbitrary rational polynomial weight $h(i)$. Substitution of $g=D^{-1}h$ in the same telescoping identity gives the corresponding sum, including its constant term.

## 5. Why the original equations determine the answer

A comparison of coefficients in (1) needs justification because the two Fibonacci factors depend on $n$. The simultaneous requirement (2) gives a short argument that uses only three evaluations for each degree.

Suppose two triples satisfy the defining equations and agree at every index below $m$. In (2) only the constant terms can differ. Let $u,v$ denote the respective differences of these constants and let $w$ denote the difference of the two values of $c_m$. Subtraction in (1) gives

$$u F_n+v F_{n+1}+w=0\quad(n\geq0).$$

At $n=0,1,2$ the three equations are

$$v+w=0,\qquad u+v+w=0,\qquad u+2v+w=0.$$

Thus $u=v=w=0$. The two differences of sequence entries are $(-1)^m u$ and $(-1)^m v$. This proves equality at $m$, including the base case with no preceding indices.

**Derivation of the conjectures.** Apply $D^{-1}$ to (9). By (11) the result is

$$p_m=[V]_m+\frac{V_{m+1}}{m+1}. \qquad (13)$$

Rearranging proves (5). Translating the argument by one gives (4). Evaluating (5) at zero gives (3), since $p_m(0)=0$. Evaluating both polynomial formulas at zero and using $p_m(1)=1$ yields (6) and (7) with the indicated signs. The initial values follow from $D1=1$.

## 6. An integer recurrence

Although the coefficients in (10) are rational, all the numbers $M_m,N_m,c_m$ are integers. To see this directly, write

$$d_{m,j}=\binom{m}{j}\left(1-(-1)^{m-j}\right).$$

Expansion of (8) on $x^m$ gives

$$D(x^m)=x^m+\sum_{j=0}^{m-1}d_{m,j}x^j.$$

Applying the inverse operator yields

$$V_m(x)=x^m-\sum_{j=0}^{m-1}d_{m,j}V_j(x). \qquad (14)$$

The sum is empty for $m=0$. Induction proves that $V_m$ takes integer values at every integer, in particular at zero and one. Formula (11) and the definitions after (12) now prove the integrality assertions. Moreover (12) shows that every coefficient of both polynomials is integral.

For example $V_1=x-2$, $V_2=x^2-4x+8$ and $V_3=x^3-6x^2+24x-50$. Translation by one gives the first three nonconstant $U_m$. Thus the signs of the two constant sequences are fixed already by evaluation at two adjacent integers.

The same recurrence explains why integer entries appear in the inverse of the rational array in [1]. The precise relation involves one more finite difference.

## 7. The inverse matrix

Number rows and columns from zero. Let the first row of $B$ be $(1,0,\ldots)$ and row $m+1$ consist of the coefficients of $Dp_m$ in increasing order. Thus $B_{m+1,m+1}=1/(m+1)$. For all $m\geq0$ put

$$I_m(x)=V_m(0)+x(x^m-U_m(x)). \qquad (15)$$

**Theorem 2.** In every leading square truncation of $B$, row $m$ of the inverse consists of the coefficients of $I_m$. Both multiplication orders give the identity matrix.

To prove this, define the linear operator

$$Eg(x)=g(0)+x(g(x)-g(x-1)).$$

By (8) and (11), $EV_m=I_m$. Also $E1=1$ and $Ep_m=x^{m+1}$. Applying $E$ to (13) proves

$$\sum_{j=0}^{m} B_{m,j}I_j(x)=x^m\quad(m\geq0), \qquad (16)$$

where the first row follows from $I_0=1$. The leading terms cancel in (15) because $U_m$ is monic, so $\deg I_m\leq m$. Taking coefficients in (16) proves a right inverse in every finite size, hence also a left inverse.

The first column is $-c_m$. Column $j+1$ for $0\leq j<m$ equals $-\binom{m}{j}(-1)^{m-j}M_{m-j}$. This proves integrality and identifies the observed columns of [1].

## 8. Row sums and numerical checks

Evaluating (15) at one gives $I_m(1)=V_m(0)+1-V_m(2)$. But $DV_m(1)=1$, so

$$I_m(1)=V_m(1)=U_m(0)=(-1)^mM_m.$$

For $m\geq1$ this is the negative of the entry in column one, with zero-based numbering. The first six rows agree with the array printed on page 53 of [1]. The corresponding defining sequences are shown below.

| $m$ | $M_m$ | $N_m$ | $c_m$ |
| --- | --- | --- | --- |
| 0 | 1 | 1 | $-1$ |
| 1 | 1 | 2 | 2 |
| 2 | 5 | 8 | $-8$ |
| 3 | 31 | 50 | 50 |
| 4 | 257 | 416 | $-416$ |
| 5 | 2671 | 4322 | 4322 |

For an independent check we recovered $M_m,N_m,c_m$ by solving (1) at $n=0,1,2$ in ascending order of $m$. A second calculation reconstructed $p_m$ by its backward difference and its value at zero. It used exact rational arithmetic throughout.

We checked 2,091 sums with $0\leq m\leq40$, $0\leq n\leq50$, all five recurrences through output index 40, and both matrix products in size 41. These checks are independent of the unbounded proofs.

## 9. Formal verification

The Lean definition **Source** quantifies over all nonnegative $m,n$ in (1) and incorporates (2) directly. The theorem **exists_source** gives a witness. The theorem **identify** shows that every witness is the one constructed by the inverse operator. Thus the recurrences are consequences of the defining equations.

In the formalization **a** and **b** carry the index $m$ of the sum of powers, one less than the original first subscript. The theorem **evaluates** uses Faulhaber’s formula with the positive first Bernoulli number. Theorem **b_coeff** checks the exceptional entries. Theorem **journal** proves (3)–(7) together, and **integers** verifies integrality.

The matrix statements are **matrix_inverse**, **left_product**, **integer_inverse** and **inverse_entries**. The five conjectures are treated as one coupled problem.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] A. G. Shannon and R. L. Ollerton. [A Note on Ledin’s Summation Problem](https://www.fq.math.ca/Papers/59-1/shannon04022020.pdf#page=7). The Fibonacci Quarterly 59 (2021), 47–56. Conjectures 1–5, pp. 53–55.

[2] K. Adegoke. [On Ledin and Brousseau’s summation problems](https://arxiv.org/pdf/2108.04113#page=24). Closing discussion, p. 24.

[3] G. Dresden. [On the Brousseau sums](https://math.colgate.edu/~integers/w105/w105.pdf#page=16). INTEGERS 22 (2022), A105, p. 16.
