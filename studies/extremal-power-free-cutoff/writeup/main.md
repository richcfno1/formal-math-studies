# A uniform exponent bound for extremal power-free words

> Technical note for the Lean formalization. The main statement is [`Powers.prove26`](../lean/Powers.lean). This study has not undergone journal peer review.

**Result.** Every word avoiding exponents at least 12 can be extended by inserting one letter while retaining this property, provided the alphabet has at least two letters. We prove a uniform statement for all ordinary and strict thresholds at least 12. At threshold $4k+8$ or higher, a word meeting the avoidance condition and having length $N$ has at most $\lfloor N/k\rfloor$ distinct extensions that fail. This proves Conjecture 26 of Mol, Rampersad and Shallit, including their binary Conjecture 5. We give an elementary argument and a Lean 4 formalization.

## 1   Definitions and result

For a nonempty word $u$, a period is a positive integer $p$ such that letters at distance $p$ agree whenever both indices lie in $u$. Its exponent is $|u|/p$ for the least such $p$. A factor is contiguous. Following [1], we use the ordered thresholds $b$ and $b^+$ for every real $b$, with $b^+$ immediately above $b$. Write $v(\beta)=b$ for either threshold.

A word is $\beta$-free if every nonempty factor has exponent strictly below $b$ when $\beta=b$, or at most $b$ when $\beta=b^+$. An extension inserts a single alphabet letter at any gap, including the ends. A $\beta$-free word is extremal if all its extensions fail to be $\beta$-free.

Let $F_\beta(w)$ and $G_\beta(w)$ count the distinct failing and successful extension words, respectively. Write $N=|w|$ and let $n$ denote the alphabet size.

**Theorem 1.** If $w$ is $\beta$-free, $k$ is a positive integer and $v(\beta)\geq4k+8$, then

$$ kF_\beta(w)\leq N. \qquad (1) $$

**Corollary 2.** For $n\geq2$ and $v(\beta)\geq12$, every $\beta$-free word satisfies

$$ G_\beta(w)\geq n+(n-2)N. \qquad (2) $$

## 2   Why counting extension words suffices

For each gap immediately before a letter of $w$, try all letters different from that letter. At the final gap try every letter. These choices produce

$$ N(n-1)+n \qquad (3) $$

distinct words. Choices at the same gap put different letters in the same position. For gaps $g<h$, compare index $g$ using zero-based numbering. The earlier insertion differs from $w[g]$, whereas the later one leaves this index unchanged.

By (1), the number of successes among these choices is at least

$$ N(n-1)+n-\left\lfloor N/k\right\rfloor. \qquad (4) $$

Taking $k=1$ gives (2). In particular, a binary word has at least two successful extension words when $v(\beta)\geq12$. The cutoff $\alpha_n=12$ therefore works for every $n\geq2$ in [1, Conjecture 26], and $\alpha=12$ works in [1, Conjecture 5].

We prove (1) by assigning $k$ different integers from $\{1,\ldots,N\}$ to each failing extension word. The same extension can be obtained from several insertion gaps. We show that if any two assignments share an integer, the resulting extension words coincide. One can therefore choose a single insertion description per output.

## 3   Coordinates and orientation

Number the gaps of $w$ from 0 to $N$. If $z$ is obtained by inserting at gap $g$, the letters of $z$ before $g$ equal those of $w$ at the same indices. After $g$ they equal the letters of $w$ one index earlier.

Suppose a forbidden factor occupies the half-open interval $[l,r)$ of $z$. Then $r>g$, since otherwise this factor would already be in $w$. If we reverse both words, the gap becomes $N-g$ and the interval becomes $[N+1-r,N+1-l)$. Reversal preserves all periods and the exponent, so the reversed original word is also $\beta$-free.

## 4   Two periods force a common continuation

We first record a local fact about two words. It allows the periods to differ and uses no minimality assumption.

**Lemma 3.** Suppose $u$ has period $p$ on $[l,r)$, $v$ has period $q$ on $[j,s)$, and the two words agree before index $x$. If

$$ l+p+q\leq x,\qquad j+p+q\leq x, \qquad (5) $$

then the two words agree at every index below $\min(r,s)$.

**Proof.** Induct on $i$ in the range $x\leq i<\min(r,s)$. All three indices $i-p$, $i-q$ and $i-p-q$ lie in the known common prefix. The period conditions and the induction hypothesis give

$$ u[i]=u[i-p]=v[i-p]=v[i-p-q] $$

$$ =u[i-p-q]=u[i-q]=v[i-q]=v[i]. $$

Each periodic comparison stays inside its own interval by (5). This proves the lemma.

**Lemma 4.** Suppose $u,v$ are extensions of the same $\beta$-free word $w$. Suppose their intervals in Lemma 3 are forbidden factors with respective least periods $p,q$. If a common index $x$ satisfies (5) and lies at or before both insertion gaps, then $u=v$.

**Proof.** The two words agree before $x$, because they still equal $w$ there. Lemma 3 gives agreement before $e=\min(r,s)$. One of the forbidden factors ends at $e$. That entire factor occurs at the same coordinates in both words. In particular, it has exactly the same least period in each.

Both insertion gaps must therefore be strictly less than $e$. Otherwise the shared forbidden factor appears in the original word. From index $e$ onward both words are the same shifted suffix of $w$. This proves equality of the full extension words.

The same conclusion holds for reversed extensions. It remains to assign positions in a way that identifies a common orientation and makes the inequalities (5) automatic.

## 5   Assigning the positions

Fix one failing extension $z$ at gap $g$. Choose a forbidden factor $[l,r)$ with least period $p$. Its length satisfies $r-l\geq(4k+8)p$. Choose the power of two $b$ determined by

$$ b\leq p<2b. \qquad (6) $$

Let $x_0$ be the least integer at least $l+p+2b$ congruent to $b$ modulo $4b$. For $0\leq i<k$ define

$$ x_i=x_0+4ib,\qquad y_i=x_i+2b. \qquad (7) $$

The bounds $l+p+2b\leq x_0\leq l+p+6b-1$ give

$$ y_{k-1}+p+2b\leq l+2p+(4k+6)b-1\leq r-1. \qquad (8) $$

Thus all the positions in (7) are positive and at most $N$. Indeed $r\leq N+1$. For each pair choose one position by the following rule.

**Forward case.** If $x_i\leq g$, use $x_i$. It lies before or at the gap and is at least $p+2b$ past the start of the forbidden factor.

**Reverse case.** If $g<x_i$, use $y_i$ as the assigned position in the original coordinates. In reversed coordinates compare at $N-y_i$. We have

$$ N+1-r+p+2b\leq N-y_i\leq N-g. \qquad (9) $$

The left inequality follows from (8), and the right one follows from $g<x_i<y_i$. Thus the same margin condition holds in the reversed words. Since $x_i<y_i<x_{i+1}$ whenever the next pair exists, this assigns $k$ distinct positions to $z$.

**Example.** Insert an $a$ into $a^{15}$ at threshold 16, taking $k=2$. The result has length 16 with period one. The pairs are $(5,7)$ and $(9,11)$. At gap 6 the assigned positions are 5 and 11. Moving the insertion can change the assignment while leaving the output word unchanged.

## 6   Collisions and the counting bound

Any assigned integer $h$ has one of the forms

$$ h=(4t+1)b\quad\mathrm{or}\quad h=(4t+3)b. \qquad (10) $$

Both odd coefficients determine the same decoding rule. The greatest power of two dividing $h$ is $b$. The residue of $h/b$ modulo four specifies the orientation. Consequently two assignments sharing $h$ use the same value of $b$ and the same orientation.

Work in that orientation and let $x$ be the common comparison index, either $h$ or $N-h$. Let the two forbidden intervals have starts $l,j$ and least periods $p,q$. From the assignment we obtain

$$ l+p+2b\leq x,\qquad j+q+2b\leq x. $$

By (6) both $p,q$ are less than $2b$, so these inequalities imply (5). The index $x$ is at or before both oriented gaps. Lemma 4 gives equality of the extension words, since equality of reversals is also sufficient.

Now fix one assignment for each failing output. The sets of assigned positions for distinct outputs are disjoint, and each contains $k$ elements. They all lie in the same set of $N$ positions. This proves (1) and completes the proof of Theorem 1.

## 7   Scope

The bound 12 is sufficient. The suggestion $\alpha=(8/3)^+$ discussed after Conjecture 5 in [1] would be sharper. The argument above does not determine the smallest cutoff or the exact extremal repetition threshold asked for in [1, Problem 27]. It also leaves Conjecture 25, a distinct existence question at the repetition threshold, untouched.

The squarefree problem studied in [2, 3] fixes exponent two and varies the alphabet size. Here the same cutoff applies even to a binary alphabet. The two parameters enter the proof separately. Periodicity bounds the number of failures, and the alphabet size supplies the lower bound (3) for the available choices.

## 8   Formal verification and finite tests

The Lean development uses finite lists and a pair consisting of a real value and a Boolean flag for the two kinds of threshold. The relation `AtLeast` includes equality in the extended order. The structure `Violation` records the interval endpoints, the least positive period, and the exponent comparison. Both exterior gaps occur in the definition of `Extremal`.

The key theorem `Aligned.unique` is Lemma 4 with the two inequalities derived from the common scale. The definition `Charge` handles the orientation and the theorem `charges` produces the positions in (7). Injectivity of the assignment on pairs consisting of a failing output and one of its $k$ indices proves `Powers.failed_bound`. The statements `prove26` and `prove5` use the ordinary threshold 12, including equality.

An independent check enumerates all binary inputs of lengths 0 through 11 at threshold 12. It also tests words constructed by deleting one letter from a periodic word and sometimes adding short contexts. The periods used in this second set are $1,2,3,4,5,7,8$. Both ordinary and strict cutoffs occur. The script tests multiple descriptions of the same insertion output, recording all positions assigned to it.

| Test family | Inputs | Failing outputs |
|---|---|---|
| Short binary words | 4,095 | 2 |
| Periodic tests | 434 | 678 |

Counts of outputs are summed over inputs. The finite tests are separate from the proof for arbitrary words and real thresholds.

### References

[1] L. Mol, N. Rampersad and J. Shallit. [Extremal Overlap-Free and Extremal β-Free Binary Words](https://doi.org/10.37236/9703). Electron. J. Combin. 27 (4) (2020), P4.42. [Definitions](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p42/pdf/#page=2), [Conjecture 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p42/pdf/#page=3), [Conjecture 26](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p42/pdf/#page=13).

[2] J. Grytczuk, H. Kordulewski and A. Niewiadomski. [Extremal Square-free Words](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v27i1p48). Electron. J. Combin. 27 (1) (2020), P1.48.

[3] E. K. Hng and S. Rathke. [No extremal square-free words over alphabets of size at least 5](https://arxiv.org/abs/2608.10591). Preprint, arXiv:2608.10591 (2026).
