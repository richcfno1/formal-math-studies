# Affine subsequences and gaps in a complementary equation

> Technical notes for the [Lean formalization](../README.md). This independent reproof is an informal, unreviewed exposition. No priority claim is made.

**Summary.** Gupta [3, Section 8.1] settled Conjecture 8 of Kimberling and Moses. We give a Lean formalization for that equation, distinguishing the two gap sets, and prove rigidity of affine subsequences of its indicator. We obtain infinite kernels in every integer base and a uniform discrepancy bound on progressions with step prime to three.

## 1   Two gap sets

Let $a,b$ be strictly increasing sequences partitioning the positive integers, indexed from zero. Theorem 7 of [1] considers

$$b_0=1,\qquad a_n=b_{2n}+b_{4n}+1.\qquad (1)$$

It locates $a_n$ in $\{7n+3,7n+4\}$. Let $r$ enumerate in increasing order the indices where the larger value occurs, as in [1, equation (10)]. Put $G(u)=\{u_{i+1}-u_i:i\geq0\}$.

**Theorem 1.** The solution of (1) exists and is unique. The sequence $r$ is infinite and satisfies no eventual homogeneous linear recurrence with constant coefficients in characteristic zero. Moreover,

$$G(r)=\{1,2,3,4,5\},\qquad G(a)=\{6,7,8\}.\qquad (2)$$

Conjecture 8 on page 9 uses $a$ in the displayed gap formula but refers to $r$ in the surrounding discussion. Under the printed subscript the five-gap assertion is false. For the indices in (10) it holds. A gap of five runs from 68 to 73, between the 28th and 29th displayed-sequence terms when counted from one.

**Theorem 2.** Write $u(n)=a_n-7n-3$. If $3\nmid AC$ and $A,B,C,D$ are nonnegative integers, then

$$u(An+B)=u(Cn+D)\ \ \text{for all }n\geq0\quad\Longrightarrow\quad A=C,\ B=D.\qquad (3)$$

Sections 4 and 5 give the consequences for recurrence, automaticity and density.

## 2   Solving the equation

Define a binary sequence by the well-founded rules

$$u(3n)=0,\qquad u(3n+1)=1-u(n),\qquad u(3n+2)=1-u(2n+1).\qquad (4)$$

Set $a_n=7n+3+u(n)$. Form $b$ in consecutive blocks of six by taking

$$(b_{6n+j}-7n)_{0\leq j<6}=(1,2,4-u(n),5,6,7).\qquad (5)$$

In each interval from $7n+1$ to $7n+7$, the six entries of $b$ fill exactly the complement of $a_n$. Both sequences are increasing. Evaluating $b_{2n}+b_{4n}+1-7n$ for $n=3k,3k+1,3k+2$ gives respectively $3$, $4-u(k)$ and $4-u(2k+1)$. Equation (4) now proves (1).

For uniqueness let $(a',b')$ be another solution and suppose $b_j=b'_j$ for $j<i$. If $b_i<b'_i$, then $b_i$ cannot occur in $b'$, hence equals $a'_k$ for some $k$. We have $b'_{4k}<a'_k<b'_i$, so $4k<i$. The equations force $a_k=a'_k=b_i$, a contradiction. Interchanging the solutions excludes the reverse inequality. Induction proves equality, first for $b$ and then for $a$.

**Gaps.** Two substitutions in (4) show that

$$u(9n+1)=u(9n+5)=1.\qquad (6)$$

Thus every interval of five consecutive nonnegative integers contains a marked point. In particular $r$ is infinite and no gap exceeds five. For the reverse inclusion, direct evaluation of (4) gives the following consecutive pairs in $r$.

| Gap | Left endpoint | Right endpoint |
|---|---|---|
| $1$ | $13$ | $14$ |
| $2$ | $5$ | $7$ |
| $3$ | $7$ | $10$ |
| $4$ | $1$ | $5$ |
| $5$ | $68$ | $73$ |

The identity $a_{n+1}-a_n=7+u(n+1)-u(n)$ gives $G(a)\subseteq\{6,7,8\}$. Its first three gaps are $8,6,7$.

## 3   Rigidity of affine subsequences

Assume the equality in (3). For any residue $r$ modulo three, the sequence $u(A(3n+r)+B)$ is identically zero precisely when $Ar+B$ is divisible by three. Indeed, otherwise $3An+Ar+B$ runs through all three lifts modulo nine of a nonzero residue, and (6) supplies a one. Thus $Ar+B$ and $Cr+D$ have the same zero class.

First assume $A\equiv C\pmod{3}$. Then $B\equiv D\pmod{3}$. We prove by simultaneous induction, for all such equalities, that both congruences hold modulo $3^k$ for every $k$. The case $k=0$ is immediate.

Take $r\geq0$ with $Ar+B\equiv Cr+D\equiv t\pmod{3}$ for $t=1$ or $2$. The nonzero branches of (4) have the common form

$$u(z)=1-u((tz-1)/3)\qquad(z\equiv t\pmod{3}).$$

Substitute $3n+r$ into (3). After cancelling the complements, the new slopes are $tA,tC$ and the offsets are $(t(Ar+B)-1)/3$ and $(t(Cr+D)-1)/3$. The slopes are still nonzero and equal modulo three. By induction the offsets agree modulo $3^k$. Multiply by three and cancel the unit $t$ to obtain

$$Ar+B\equiv Cr+D\pmod{3^{k+1}}.\qquad (7)$$

Choose two consecutive values of $r$ avoiding the common zero class. Subtracting (7) for these values gives $A\equiv C$ modulo $3^{k+1}$ and then $B\equiv D$ modulo the same power. Taking a power larger than all four parameters proves equality.

If $A,C$ are distinct modulo three, the common zero class forces the other two classes to be interchanged. Use first the class with left residue one and right residue two. The child slopes are $A,2C$, now congruent and nonzero modulo three. The preceding proof yields $A=2C$. The other class yields $2A=C$, impossible. This proves Theorem 2.

In particular, $u$ has no eventual period $p>0$. If one started at $N$, apply (3) to the offsets $N$ and $N+p$ with both slopes one.

## 4   Recurrences and integer bases

Suppose for all sufficiently large $n$ that $r_{n+d}=\sum_{j<d}c_j r_{n+j}$ over a field of characteristic zero. Subtracting consecutive identities gives the same relation on the gaps. By (2) there are only finitely many length-$d$ gap blocks. Two equal blocks after the starting threshold have identical continuations, since the relation determines each next value. Equality of natural numbers follows from characteristic zero.

Choose starting positions $i<j$ for those identical tails and put $p=r_j-r_i>0$. Adding the corresponding gaps gives

$$r_{j+h}=r_{i+h}+p\qquad(h\geq0).$$

Translation by $p$ therefore takes all marked positions from $r_i$ onwards bijectively onto the marked positions from $r_j$ onwards. This contradicts the absence of an eventual period for $u$ and completes Theorem 1.

**Theorem 3.** For every integer $p\geq2$ the following $p$-kernel is infinite, so the sequence is not automatic in any integer base by Eilenberg's criterion [2].

$$\mathcal{K}_p(u)=\{(u(p^e n+j))_{n\geq0}:e\geq0,\ 0\leq j<p^e\}.$$

To see this, start with any affine subsequence $u(An+B)$ with $3\nmid A$. Write $p=3^h v$ with $3\nmid v$. We can choose a residue $0\leq j<p$ such that replacing $n$ by $pn+j$ produces, up to $h$ complementations,

$$u(MAn+B'),\qquad M=2^h v>1,\qquad 3\nmid M.$$

Indeed, at each of the first $h$ steps choose a digit $t$ such that $At+B$ has residue two modulo three, using the current slope and offset. Substitution of $3n+t$ doubles the slope and complements the value by (4). Finish by substituting $vn$. The combined offset in the input is below $3^h$.

Apply this selection twice to cancel the complementations. The kernel is closed under $n\mapsto pn+j$, so starting from $u$ it contains one affine subsequence of slope $M^{2e}$ for each $e\geq0$. Theorem 2 separates them.

## 5   Density on arithmetic progressions

For arbitrary $A,B\geq0$ with $3\nmid A$ write

$$C_{A,B}(N)=\sum_{i=0}^{N-1}u(Ai+B),\qquad D_{A,B}(N)=5C_{A,B}(N)-2N.$$

**Theorem 4.** Uniformly in the starting value and step,

$$|D_{A,B}(N)|^3\leq6561 N^2.\qquad (8)$$

In particular the marked positions have density $2/5$ on every such progression.

Split the first $3N$ terms by the three residues of $i$ modulo three. One branch vanishes, one complements a progression of step $A$ and the other complements one of step $2A$. Thus for some nonnegative $C,D$ independent of $N$,

$$C_{A,B}(3N)=2N-C_{A,C}(N)-C_{2A,D}(N).$$

It follows that $D_{A,B}(3N)=-D_{A,C}(N)-D_{2A,D}(N)$. Each extra term changes the discrepancy by either $3$ or $-2$. Consequently, for $N\leq3^k$,

$$|D_{A,B}(N)|\leq9\cdot2^k-6.$$

Indeed the bound at $k=0$ is three, and passing from $k$ to $k+1$ doubles the bound and adds at most six. If $N>0$ choose the least $k$ with $N\leq3^k$. Since $3^k\leq3N$ and $8^k\leq9^k$, cubing proves (8). The zero case is immediate.

**Formal verification.** The namespace `Complementary` includes existence and uniqueness. Theorems `conjecture8_indices` and `printed_gaps` handle the two readings separately. Theorems `affine_rigidity`, `all_bases` and `arithmetic` give (3), the infinite kernel and (8). Automaticity and density are deduced from the formal statements using [2] and (8).

### References

[1] C. Kimberling and P. J. C. Moses. [Complementary Equations with Advanced Subscripts](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=9). Journal of Integer Sequences 24 (2021), Article 21.3.3, pp. 8–10.

[2] J. Shallit. [k-regular Sequences](https://cs.uwaterloo.ca/~shallit/Talks/kreg7.pdf#page=5). Bordeaux, 12 September 2000, slide 5, Eilenberg's finite-kernel characterization.

[3] N. Gupta. [Gap Frequencies in a Complementary Sequence of Kimberling and Moses](https://zenodo.org/records/25172515/files/Gap-Frequencies.pdf). Zenodo, 13 December 2026, Sections 7 and 8.1.

## Reproducing the examples

From the study directory run `python -B scripts/check.py`. These finite computations are separate from the formal proof.
