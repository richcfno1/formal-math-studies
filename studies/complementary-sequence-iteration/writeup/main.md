# Exact iteration counts for complementary sequences

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Wu conjectured a constant bound on the number of fixed point iterations needed to compute the complementary sequence of a rapidly growing sequence. We construct a single counterexample for every proposed exponent at once. The omitted sequence can dominate any prescribed function and have successive gaps tending to infinity. On an increasing sequence of inputs, the first hitting times are exactly $2,3,4,\ldots$. We give a stopping criterion and recover an eventual positive result for sequences with nondecreasing gaps.

## 1. The conjecture and a counterexample

Let $B_1<B_2<\cdots$ be the positive integers omitted by a predicate $P$, and put $B_0=0$. Write $C(x)$ for their count up to $x$, excluding the dummy zero. Suppose the complementary sequence is infinite. To find its $n$-th term $y$, Wu [1, Algorithm 1] uses

$$x_0=n,\qquad x_{j+1}=n+C(x_j).\qquad (1)$$

We count assignments after initialization up to first arrival at $y$. The final test for equality costs no step. In [1, Conjecture 2], for $k\geq1$, growth of $B_i$ faster than $i^{1+1/k}$ is predicted to imply a bound of $k+1$ steps.

**Theorem 1.** For any function $F$ from the nonnegative integers to themselves, there is a strictly increasing omitted sequence with infinite complement such that

$$B_i\geq F(i)\ (i>0),\qquad B_{i+1}-B_i\longrightarrow\infty.$$

There are strictly increasing inputs $n_a$, for $a\geq0$, on which (1) takes exactly $a+2$ steps.

For $F(i)=i^3$, the ratio $B_i/i^{1+1/k}$ tends to infinity for every integer $k\geq1$. Even an eventual bound of $k+1$ steps is therefore false. Theorem 1 in [1] assumes a specific lower bound on successive differences and is unaffected by this example.

## 2. Exact stopping by counting backwards

Let $y$ be the desired term and $t=C(y)$. We have $B_t<y<B_{t+1}$ and $y=n+t$. Because the map in (1) is nondecreasing and fixes $y$, all iterates are at most $y$. For $x<y$ the count $x-C(x)$ of retained positive integers is less than $n$. Consequently (1) strictly increases until arrival, after at most $t$ steps.

Define $u_+=\max(u,0)$ and put

$$g(r)=y-B_{(t-r)_+},\quad R_0=0,\quad R_{j+1}=g(R_j).\qquad (2)$$

**Theorem 2.** The iteration is finished by step $j$ exactly when $R_j\geq t$.

**Proof.** Write $e_j=y-x_j$. For every nonnegative integer $r$ the following equivalences hold.

$$e_{j+1}\leq r\Longleftrightarrow C(x_j)\geq (t-r)_+\Longleftrightarrow x_j\geq B_{(t-r)_+}.$$

The last condition says $e_j\leq g(r)$. Iterating this equivalence from $r=0$ proves the theorem since $e_0=t$.

Suppose $s\geq2$, $a\geq0$, $t=s^{a+1}$ and $y=B_t+1<B_{t+1}$. Assume

$$B_t-B_{t-r}=sr\qquad(0\leq r\leq s^a).\qquad (3)$$

As long as the argument in (2) stays in this interval, $g(r)=1+sr$. Hence $R_j=1+s+\cdots+s^{j-1}$ for $1\leq j\leq a+1$. Indeed $R_0=0$ and each such geometric sum is less than $s^j$, so all arguments needed for these evaluations are allowed.

Now $s^a\leq R_{a+1}<s^{a+1}=t$. Since $g$ is nondecreasing, $R_{a+2}\geq g(s^a)=1+t$. Theorem 2 shows that precisely $a+2$ steps are required. Only the last $s^a$ gaps before rank $t$ enter (3).

## 3. Assembling infinitely many prescribed times

Put $T_a=(a+2)^{a+1}$ for $a=0,1,2,\ldots$. For $i>0$ let $a$ be the least nonnegative integer for which $i\leq T_a$, and define

$$B_i=\max_{0\leq j\leq T_a} F(j)+(a+2)i.\qquad (4)$$

The maximum dominates $F(i)$. Both the offset and the slope are nondecreasing over successive blocks. Thus $B_{i+1}-B_i\geq a+2$ for $i$ in block $a$, including its last index. The slopes tend to infinity. Also $B_i\geq2i$, so at least $i$ positive integers up to $B_i$ are retained.

For block $a$ take $s=a+2$ and $t=T_a$. The ranks from $t-s^a$ through $t$ inclusive all belong to this block. For $a=0$ the first of these is 1. Otherwise

$$T_{a-1}=(s-1)^a < s^a \leq (s-1)s^a=t-s^a.$$

Thus (3) holds, and the input $n_a=B_t+1-t$ requires exactly $a+2$ steps. These inputs are strictly increasing because $i\mapsto B_i+1-i$ increases strictly. This proves Theorem 1.

**A cubic envelope.** With $F(i)=i^3$, (4) starts at 10, 12 and then jumps to 738. For the second block the input $748$ follows the orbit $748,754,756,757$. The first two iterations miss the desired term even though $B_i/i^2\to\infty$.

| Block | Last omitted rank | Input and steps |
|---|---|---|
| 0 | 2 | 11 in 2 |
| 1 | 9 | 748 in 3 |
| 2 | 64 | 262337 in 4 |
| 3 | 625 | 244143126 in 5 |

A large jump pays for the global growth in (4), while the fixed point iteration near the end of the block sees only the local spacing.

## 4. A positive result under discrete convexity

**Theorem 3.** Let the differences $B_{i+1}-B_i$ be nondecreasing from $i=0$. At an input with $t$ omitted integers preceding its target, a sufficient condition for termination in at most $k+1$ steps is

$$B_t^k\geq t^{k+1}.\qquad (5)$$

In particular, the growth assumption in Wu's conjecture then gives the claimed step bound for all sufficiently large inputs.

**Proof.** Convexity gives the chord inequality

$$t(B_t-B_{t-r})\geq rB_t\qquad (0\leq r\leq t).$$

Indeed, the first $t-r$ differences are bounded above by $B_{t-r+1}-B_{t-r}$, while the last $r$ differences are at least that large. Multiplication and addition give the displayed inequality, also valid when $r=0$ or $r=t$.

If the iteration has not finished by step $j+1$, then

$$t^j R_{j+1}\geq B_t^j.\qquad (6)$$

The base case follows from $R_1=y-B_t\geq1$. Before arrival $R_j<t$ by Theorem 2. The chord inequality applied at $r=R_j$ gives $t R_{j+1}\geq B_t R_j$, yielding (6) by induction. With $j=k$, (5) and (6) contradict $R_{k+1}<t$. The eventual implication follows since $n\geq B_T$ forces $t\geq T$.

**Verification.** The main Lean statements include `Wu.refute`, `universal`, `stopping` and `convex_wu`. The growth test uses all integer thresholds on $B_i^k/i^{k+1}$. A separate exact program checks (2) on all 8192 omission patterns through 13, and runs (1) on 26 blocks of (4).

### Reference

[1] C. W. Wu, [Algorithms for Complementary Sequences](https://math.colgate.edu/~integers/z95/z95.pdf), INTEGERS 25 (2025), A95, Algorithm 1 and Theorem 1, p. 4, Conjecture 2, p. 18.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
