# A trace count from repeated meets

## 1. The single-sample estimate

Let $X$ be a uniformly selected entry of a nonempty finite list of subsets of $[n]$. The list can have repeats. Assume
$$
\Pr(i\in X)=1/2,\qquad
\Pr(i,j\in X)\le 1/4\quad(i\ne j).
$$
For each $A\subseteq[n]$, define $p_A=\Pr(A\subseteq X)$ and the integer score
$$
U_A(X)=1+\sum_{i\in A}(2\mathbf1_{i\in X}-1).
$$
Each summand has mean zero and square one. A product of two distinct summands has expectation $4\Pr(i,j\in X)-1\le0$. Expanding the square gives $\mathbb E U_A^2\le1+|A|$. On the event $A\subseteq X$ the score equals $1+|A|$. Thus
$$
p_A(1+|A|)\le1. \tag{1}
$$

In the pairwise independent case this is the all-ones instance of the unbiased min-entropy bound of [Gavinsky and Pudlák, Theorem 3.2](https://arxiv.org/pdf/1503.08154#page=5) applied to the coordinates of $A$. Under our one-sided hypotheses the argument only needs the all-ones event. Flipping an arbitrary subset of coordinates can reverse a sign in the pair bound, so we do not infer the same upper bound for every bit pattern from these assumptions.

## 2. Repeated intersections

For a positive integer $r$, take $r$ independent copies from the list. Put $Y=X_1\cap\cdots\cap X_r$. Let $T$ be any family containing every possible value of $Y$. Since $Y=A$ implies $A\subseteq X_j$ for every $j$, (1) gives
$$
\Pr(Y=A)(1+|A|)^r\le p_A^r(1+|A|)^r\le1.
$$
Sum over $A\in T$ and apply the power mean inequality. Each point survives with probability $2^{-r}$, hence
$$
|T|\ge \mathbb E(1+|Y|)^r
\ge (1+\mathbb E|Y|)^r
=(1+n/2^r)^r. \tag{2}
$$

The formal proof draws words indexed by a finite type of size $r$ with replacement. For a fixed $A$, words whose intersection contains $A$ are in bijection with words over the list entries containing $A$. A separate lemma counts the total size by summing this identity over singleton sets. The power mean step uses only integer arithmetic. For numbers $x,y\ge0$ the rearrangement bound
$$
x^k y+y^k x\le x^{k+1}+y^{k+1}
$$
follows by ordering $x,y$. Summing this over all ordered pairs of values and inducting on $k$ yields the needed inequality after clearing denominators. The total number of sample words is positive, so it can be cancelled. The Lean conclusion is $(2^r+n)^r\le |T|(2^r)^r$.

## 3. Traces of a closed family

Take $F$ a nonempty finite intersection-closed family and $S$ a set of $n$ marked points. Use the rows of $F$ as the sample indices. Send each row to its restriction to $S$. The resulting list retains repetitions, so the hypotheses refer to frequencies in the original family. The distinct images form the trace family $T$. Restriction commutes with intersection, so the trace family contains every output used in (2). This is where intersection closure is used. Neither a top nor an empty row is required.

If $n\ge4^r$, then $2^r+n>4^r$. Inserting this strict inequality into (2) gives $|F|\ge|T|>2^{r^2}$. The contrapositive on a set of balanced columns yields the strict overlap conclusion in the README. For $n\ge2$, choosing a positive integer $r$ nearest to $(\log_2 n)/2$ in (2) also gives
$$
\log_2|T|\ge r(\log_2 n-r)\ge \frac{(\log_2 n)^2-1}{4}.
$$
This last logarithmic interpretation is a mathematical consequence of the finite statement. The Lean file uses the integer inequalities throughout.

For a concrete check, the list $111,100,010,001$ has balanced columns, each pair occurs together once, and its intersection closure has five traces. The Lean example verifies the balance and overlap hypotheses and that the five displayed patterns including the added empty set form a closed family containing the list.
