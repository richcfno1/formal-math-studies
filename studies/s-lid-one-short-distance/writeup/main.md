# A recurrence and greedy forms with one short distance

*Technical note accompanying the Lean formalization.*

**Result.** We prove Conjecture 2.8 of Dantas e Moura et al. by estimating the largest attainable sum before attempting to identify the first missing sum. Two indices become compulsory in any putative representation of the candidate. Their presence leaves a smaller missing sum. A greedy algorithm gives canonical representations, whose number has an explicit binomial formula.

## 1. The problem

Write $[m]=\{1,\ldots,m\}$. Fix $k\geq2$ and put $S=[k]\setminus\{k-1\}$. A subset of positive indices is legal if no two indices have absolute difference in $S$. Define $a_n$ to be the least positive integer missing from the sums over legal subsets of $[n-1]$, starting with $a_1=1$. This is the sequence of [1, Definitions 1.9 and 1.10].

**Theorem 1.** For all $k\geq2$ one has $a_i=i$ for $1\leq i\leq k$, then $a_{k+1}=k+2$, and

$$a_{n+1}=a_n+a_{n-k}\qquad(n\geq k+1). \qquad (1)$$

The published conjecture starts at $n>k+1$. Proposition 2.3 of [1] handles $k=2$. The general theorem there applies for $k\geq11$ by Example 3.11. We derive (1) uniformly, including the intervening parameters and one earlier step. No terms computed in [3] are needed.

## 2. How an upper bound on sums helps

For a finite index set $L$ write $s(L)=\sum_{j\in L}a_j$. Let $M_m$ be the largest legal sum on $[m]$, including the empty sum. Thus $M_0=0$. For convenience put $a_0=0$ in estimates. Finitely many sums are available at each stage, so the least missing positive value exists. All values from zero through $a_i-1$ occur before index $i$, and the singleton then supplies $a_i$. Consequently $a_{i+1}>a_i$.

**Lower estimate.** Whenever $n>k$ we have

$$a_{n+1}\geq a_n+a_{n-k}. \qquad (2)$$

Indeed, for $0\leq y<a_{n-k}$ choose a legal sum for $y$ on $[n-k-1]$. Adjoining $n$ preserves legality since every new distance exceeds $k$. The resulting interval starts at $a_n$ and extends the previously available interval by $a_{n-k}$ values. This is the argument of [1, Proposition 1.11].

**Upper estimate.** The smallest allowed distance is $k-1$. On deleting the largest selected index from a nonempty legal set in $[m]$, all remaining indices are at most $m-k+1$. Thus

$$M_m\leq a_m+M_{m-k+1}\qquad(m\geq k). \qquad (3)$$

For $1\leq m<k$ there can be only one selected index, giving $M_m=a_m$. The first $k$ terms now follow successively. On $[k]$ the sole possible pair is $\{1,k\}$. Its sum is $k+1$, so the next missing value is $k+2$.

## 3. The exceptional distance two

For $k=2$ the forbidden set consists only of 2. The minimum gap in (3) is then one. We use the forbidden distance directly to prove

$$M_m<a_{m+2}\qquad(m\geq0,\ k=2). \qquad (4)$$

The cases $m=0,1,2$ follow from $M_0=0$, $M_1=1$, $M_2=3$ and $a_3=4$. Suppose $m\geq3$ and apply strong induction. Sets omitting $m$ give sums at most $M_{m-1}<a_{m+1}$. If $m$ is present, $m-2$ is absent.

When $m-1$ is also absent the sum is bounded by $a_m+M_{m-3}$. By induction the latter is strictly less than $a_m+a_{m-1}$. By increase and (2) this is below $a_{m+2}$.

When $m-1$ is present, it excludes $m-3$ as well. After the top two indices have been deleted the remaining sum is less than $a_{m-2}$ by induction at $m-4$ if $m\geq4$, and is zero if $m=3$. Consequently the original sum is less than

$$a_m+a_{m-1}+a_{m-2}\leq a_{m+1}+a_{m-1}\leq a_{m+2}.$$

Both comparisons are instances of (2). This proves (4) without invoking a previously established case of the desired equality. The extra unit of precision will let us use the same induction for all parameters.

## 4. Three simultaneous estimates

**Lemma 2.** At every $m\geq0$ we have the following bounds, with the middle one required only at $m\geq k$.

$$M_m<a_m+a_{m+1}, \qquad (5)$$

$$M_m<a_{m+2}+a_{m+2-k}\quad(m\geq k), \qquad (6)$$

$$M_m<a_{m+3}. \qquad (7)$$

**Proof.** For $m<k$ the claims follow from the single-index bound. Suppose $m\geq k$ and write $r=m+1-k$. Then $1\leq r<m$. Assume the estimates at all smaller indices.

For $k\geq3$ use (7) at $r$ to get $M_r<a_{r+3}\leq a_{m+1}$. For $k=2$ use (4) at $r$ to obtain $M_r<a_{r+2}=a_{m+1}$. In both cases, (3) now implies (5).

A different application of (3), this time with (5) at $r$, yields

$$M_m<a_m+a_r+a_{r+1}<a_{m+1}+a_r+a_{r+1}.$$

Since $a_{m+1}+a_r\leq a_{m+2}$ by (2), this proves (6). Applying (2) at $m+2$ converts (6) into (7), closing the induction. The argument used only lower estimates on the growth of the sequence.

## 5. Forcing the final two indices

Fix $n\geq k+1$ and write $D=a_n+a_{n-k}$. By (2) it suffices to rule out a legal sum $D$ on $[n]$. If such a sum uses $n$, the rest totals $a_{n-k}$. No index larger than $n-k$ can contribute to that amount. Index $n-k$ itself is forbidden at distance $k$ from $n$. This leaves a representation on $[n-k-1]$, contradicting the definition.

For $n=k+1$, omission of $n$ gives at most $M_k=k+1<D$. Now assume $n\geq k+2$ and that (1) holds at the preceding step. By (6) at $m=n-2$, omitting both $n$ and $n-1$ gives strictly less than $D$. Thus $n-1$ is compulsory. The required remainder is

$$D-a_{n-1}=a_{n-k-1}+a_{n-k}. \qquad (8)$$

The largest possible remaining index is $(n-1)-(k-1)=n-k$. Omitting that index would leave at most $M_{n-k-1}$, strictly smaller than (8) by (5). Hence $n-k$ is also compulsory.

After both deletions the required sum is exactly $a_{n-k-1}$. Index $n-k-1$ was excluded by $n-1$ at distance $k$. All available indices precede $n-k-1$, so existence of this last sum would again contradict the defining minimum. This completes the induction and the proof of Theorem 1.

## 6. Canonical legal decompositions

Call a set normal if all pairwise distances exceed $k$ except that the pair $\{1,k\}$ is allowed. These sets are legal. If we decide to use index $j$, the largest remaining index allowed in a normal set is bounded by $r(j)$, where

$$r(k)=1,\qquad r(j)=\max(0,j-k-1)\quad(j\ne k).$$

The initial values and (1) give a single rule for all $j\geq1$.

$$a_{j+1}=a_j+a_{r(j)+1}. \qquad (9)$$

**Theorem 3.** The sums of normal subsets of $[m]$ give each integer in $[0,a_{m+1})$ exactly once and give no other values. Scanning indices downwards, taking a term whenever it fits the remainder, recovers the corresponding subset.

**Proof.** For $m=0$ there is just the empty sum. At a positive $m$ the sets omitting it give $[0,a_m)$ by induction. The sets using it correspond bijectively to normal sets on $[r(m)]$ and hence give $[a_m,a_{m+1})$ by (9). In this second interval the residual value is below $a_{r(m)+1}$, so every index skipped in descending to $r(m)$ is too large. This proves the algorithmic assertion too.

As $a_{x+1}>x$, starting at index $x$ suffices for every input $x$. Thus the success proportion in [1, Question 4] is one throughout this family. Unrestricted legal sums may repeat. For instance $a_2+a_{k+1}=a_1+a_{k+2}=k+4$.

## 7. An explicit term formula

Put $W(t)=\sum_{j=0}^{t}\binom{t-jk}{j}$ for $t\geq0$, interpreting a binomial coefficient with upper argument less than $j$ as zero. Set $W(t)=0$ for $t<0$. We claim

$$a_{n+1}=W(n+k)+W(n-k)\qquad(n\geq0). \qquad (10)$$

One interpretation of $W(t)$ counts subsets of $[t]$ with all distances greater than $k$ and with the first $k$ indices excluded. For $j$ selected positions subtract $k,2k,\ldots,jk$ respectively. This gives an arbitrary $j$-subset of $[t-jk]$, with the inverse given by adding back the shifts.

To count normal subsets of $[n]$, first count those without the exceptional pair. Shifting the entire set right by $k$ gives exactly the objects enumerated by $W(n+k)$. If the exceptional pair occurs, all other selected indices exceed $2k$. Removing the pair and shifting left by $k$ gives exactly the objects enumerated by $W(n-k)$. Theorem 3 now gives (10).

The formal proof instead uses Pascal’s identity. It gives $W(t+1)=W(t)+W(t-k)$ for $t\geq k$, with $W(t)=1$ for $0\leq t\leq k$. Consequently $W(n+k)=n+1$ for $0\leq n\leq k$. The right side of (10) therefore has the initial values of Theorem 1 and follows (1), as required.

## 8. Formal verification and scope

In the Lean development **Source** states a least-element property for the missing positive values. The theorem **construction** supplies an actual sequence and **unique** proves agreement at every positive index. The value at zero is immaterial. The theorem **ordered** converts the condition on ordered pairs to the absolute differences of the source. Distinct indices have distinct terms by **grows**.

The theorem **journal** proves Conjecture 2.8 exactly as printed and **recurrence** includes the earlier endpoint. The formal **spectrum** uses an existence and uniqueness quantifier, and **normal_form** proves that the greedy output is legal and is the only normal representation even when the index bound varies. The binomial evaluation is **explicit_terms**.

An independent program extended subsets by testing all selected indices directly. For $2\leq k\leq32$ it compared 2,007 least missing values with (10) and checked 2,000,443 bounded greedy inputs. These finite checks are separate from the proofs.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] G. Z. Dantas e Moura, A. Keisling, A. Lilly, A. Mauro, S. J. Miller, M. Phang and S. Velazquez Iannuzzelli. [Recurrence Relations for S-Legal Index Difference Sequences](https://fq.math.ca/Papers/61-3/miller01102023.pdf#page=9). The Fibonacci Quarterly 61 (2023), 257–274. Conjecture 2.8, p. 265.

[2] The same authors. [Preprint, arXiv:2210.10577](https://arxiv.org/abs/2210.10577).

[3] G. Z. Dantas e Moura et al. [S-LID sequences, computational repository](https://github.com/ZeusDM/S-LID-sequences).
