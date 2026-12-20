# Reconstructing prefix normal words from right-extension counts

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** For a binary prefix normal word beginning in one, the number of admissible extensions of each positive length determines the word uniquely. This proves Conjecture 18 of Burcsi, Fici, Lipták, Ruskey and Sawada. The proof recovers the common prefix by comparing the first lengths at which an extension can have a new weight. A finite counting argument then forces any longer candidate to be the densest possible continuation. Finally we exhibit a length at which one set of extensions strictly contains the other. We give a complete Lean 4 verification.

## 1   What can the counts determine?

Write $S_w(t)$ for the number of ones in the first $t$ letters of $w$, taking the entire word if $t>|w|$. Put $d_w=S_w(|w|)$. A word is **prefix normal** if every factor of length $t$ has at most $S_w(t)$ ones. Define

$$E_w(m)=\{x\in\{0,1\}^m:wx\text{ is prefix normal}\},\quad e_w(m)=|E_w(m)|.$$

Burcsi et al. [1, Lemma 17] distinguish the actual extension languages of different prefix normal words starting with one. Passing to their cardinalities at each length loses the identities of the extensions. Even unequal sets can have equal sizes for several successive lengths.

**Theorem 1.** Suppose $w,v$ are prefix normal and begin with one. If $e_w(m)=e_v(m)$ for every $m\geq1$, then $w=v$.

The initial letter is essential. Every nonempty string of zeros has just one admissible extension of each length. No equality of seed lengths, final letters or numbers of ones is assumed in the theorem.

For example, the seeds $1$ and $110$ have respective counts $2,4,7,13,22,40$ and $2,4,7,13,22,39$ at lengths one through six. The last discrepancy can arise after an earlier change in the extension sets. We shall use exact inclusions at carefully chosen lengths.

## 2   Local constraints and maximal counts

Fix a prefix normal seed $w$ of length $n$ and weight $d=d_w>0$. Let $F_w$ consist of the finite words whose factors of length $t\leq n$ all have weight at most $S_w(t)$. Define

$$B_w(t)=\max_{x\in F_w,\ |x|=t}d_x,\qquad Q_w(i)=B_w(n+i)-d.\qquad (1)$$

We usually omit the subscript on $B,Q$. Factors of words in $F_w$ remain in $F_w$. Appending zeros preserves membership. Splitting a word gives $B(i+j)\leq B(i)+B(j)$. Thus $B$ is nondecreasing with steps zero or one. For $t\leq n$, the prefix of $w$ attains $B(t)=S_w(t)$.

The successive differences of $B$ give a binary word of any desired length. Subadditivity makes this word prefix normal, with prefix counts $B(t)$ up to that length. This realizes all maxima simultaneously and continues $w$ once the length reaches $n$. It also yields the densest continuation studied via repeated greedy extension in [2]. We use only the elementary properties proved here.

For every $i$, some finite extension of length $i$ attains $Q(i)$. The function $Q$ starts at zero, takes steps zero or one and is unbounded. Indeed, one can append $0^n1$ to any word of $F_w$ and remain in $F_w$.

**Lemma 2.** Write $X=S_x$. Membership in $E_w(m)$ for $|x|=m$ is equivalent to the three conditions

$$x\in F_w,\qquad X(i)\leq Q(i)\quad(0\leq i\leq m),\qquad (2)$$

$$X(n+i+j)\leq d+X(i)+X(j)\quad(n+i+j\leq m).\qquad (3)$$

**Proof.** Prefix normality is precisely subadditivity of the prefix counts. If $wx$ is prefix normal, it lies in $F_w$. Its prefix of length $n+i$ gives (2), and splitting at lengths $n+i,n+j$ gives (3).

Conversely, when both summands are at most $n$, bound the count at their sum by $B$ using (2), then use subadditivity of $B$. When just one summand is larger, the inequality bounds a factor of $x$ of length at most $n$. When both are larger, it is (3). This last condition is automatic for $d_x\leq d$.

## 3   Recovering the common prefix

Assume henceforth that the counts agree at every positive length. Suppose the first difference occurs at position $t$ within both words. Interchange the seeds so that $S_w(t)=r$ and $S_v(t)=r+1$. Their prefix counts truncated at $r$ agree everywhere.

**Lemma 3.** The functions $Q_w,Q_v$ agree through the first index $m$ where $Q_w(m)=r+1$.

**Proof.** Consider a first disagreement at index $i$. If the smaller value, say $Q_w(i)$, is at most $r$, every member of $E_w(i)$ has weight at most $r$. The two local constraints agree on such words. For lengths beyond one seed, all longer comparisons with the other seed hold because that seed has already reached weight $r$. Condition (3) is automatic on both sides. The caps in (2) agree up to $i-1$ and favor $v$ at $i$.

Thus $E_w(i)\subseteq E_v(i)$. The latter has a word of the larger weight $Q_v(i)$, a contradiction. The same argument applies with $v,w$ exchanged. Unit steps now imply the lemma, including the index $m$.

**A reversed prefix.** For any seed $v$, let $P$ be its length-$t$ prefix. For $t\leq m$ and $S_v(t)\leq Q_v(m)$ one has

$$0^{m-t}P^{\mathrm{rev}}\in E_v(m).\qquad (4)$$

Indeed reversal and initial zeros preserve $F_v$. The total weight makes (3) automatic. At $i>m-t$ the prefix weight is $S_v(t)-S_v(m-i)$. This is at most $Q_v(i)$ by $Q_v(m)\leq Q_v(i)+B_v(m-i)$. This proves (4).

At the threshold in Lemma 3, $m\geq t$ since $Q_v(m)\leq B_v(m)$ and $S_v$ first reaches $r+1$ at $t$. Now $E_w(m)\subseteq E_v(m)$. Indeed a member has weight at most $r+1$, so all local tests at lengths at least $t$ pass for $v$, the shorter tests agree, and (3) holds for $v$. Inclusion is strict by (4), whose last $t$ letters violate the bound for $w$.

This contradiction proves agreement throughout the shorter seed. Assume from now on $n=|w|\leq |v|=N$, so $w$ is a prefix of $v$.

## 4   Forcing a gap in local counts

We have $F_v\subseteq F_w$. Put $G_w(m)=|F_w\cap\{0,1\}^m|$, and similarly for $v$. Splitting into two factors yields submultiplicativity. Separation by $n$ zeros permits arbitrary concatenations of two admissible factors, so

$$G_w(a+n+b)\geq G_w(a)G_w(b).\qquad (5)$$

**Lemma 4.** If $S_v(t)<B_w(t)$ for some $t\leq N$, then for each integer $c\geq0$ there are a length $m$, a weight $s$ and a set $U$ of words of that length and weight lying in $F_w$ with $|U|>2^cG_v(m)$.

**Proof.** Choose a maximizer $z\in F_w$ at length $t$. The word $p=0^nz0^n$ cannot occur in a word of $F_v$. Write $q=|p|$. In a word counted by $G_v(kq)$ select one of the $k$ consecutive slots of length $q$. Replace its contents by $p$ and store the deleted contents separately.

The result lies in $F_w$ by the two guards of zeros. The selected slot is recoverable because all other slots are unchanged and none previously equaled $p$. Thus the original word and slot can be recovered, giving

$$kG_v(kq)\leq2^qG_w(kq).\qquad (6)$$

Set $a=kq$ and $m=2a+n$. By (5), (6) and submultiplicativity,

$$G_w(m)\geq G_w(a)^2\geq k^2 2^{-2q} G_v(a)^2,$$

$$G_v(m)\leq 2^nG_v(a)^2.$$

Choose $k$ so large that $k^2>(2kq+n+1)2^{2q+n+c}$. Then $G_w(m)>(m+1)2^c G_v(m)$. Partitioning by the $m+1$ possible weights gives the desired class.

The gain in (6) is linear in the number of slots. Using two copies is what allows the argument to absorb the loss from fixing the weight. Equal weights will ensure uniform control of all partial sums in a long concatenation.

## 5   From local counts to actual extensions

**Lemma 5.** Let $U$ be a nonempty set of length-$m$, weight-$s$ words of $F_w$. Put $b=2n+1$ and $L=m+b$. There exists $\ell\geq0$, independent of $k$, such that

$$e_w(\ell+kL)\geq |U|^k\quad(k\geq0).\qquad (7)$$

**Proof.** Use blocks $0^nu0^n0$ for $u\in U$. In an auxiliary construction replace the last zero in each block by one. Both versions allow arbitrary concatenations in $F_w$, since every factor of length at most $n$ meets at most one nonzero part. They may also follow any word of $F_w$.

Set $a=3s+1$ and $A=aL$. The auxiliary construction gives $B_w(A)\geq a(s+1)$. Let $z$ be the densest continuation of $w$ to length $A$, given by (1). Thus $S_z(i)=B_w(i)$ up to $A$. Append $k$ ordinary blocks to $z$, writing $y$ for their concatenation and $Y=S_y$. For $i\leq kL$,

$$|LY(i)-is|\leq Ls.\qquad (8)$$

Indeed complete blocks contribute exactly their prescribed weight and a partial block contributes between zero and $s$.

The whole word $zy$ lies in $F_w$. Subadditivity of its prefix counts holds if one summand is at most $A$, since a factor of length $j\leq A$ has at most $B_w(j)=S_z(j)$ ones. For two larger summands, write them $A+i,A+j$. Assuming $A+i+j\leq kL$, (8) gives

$$LY(A+i+j)\leq LY(i)+LY(j)+As+3Ls.$$

Here $As+3Ls\leq La(s+1)\leq Ld_z$, so this is the required bound $Y(A+i+j)\leq d_z+Y(i)+Y(j)$. Thus $zy$ is prefix normal.

Take $\ell=A-n$. All block choices give distinct extensions, proving (7). The auxiliary ones were used only to bound $d_z$. They do not occur as the last letters of the appended blocks.

## 6   Equality forces the densest continuation

If the hypothesis of Lemma 4 holds, take $c=b+1$ there and apply Lemma 5. For every $k$ we have

$$e_v(\ell+kL)\leq G_v(\ell+kL)\leq 2^\ell(2^bG_v(m))^k.$$

With $k=\ell+1$ this contradicts (7) and equal extension counts. Since $v\in F_w$, the only possibility is

$$S_v(t)=B_w(t)\quad(0\leq t\leq N).\qquad (9)$$

This also gives $F_w=F_v$, because every factor of length $t$ in a word of $F_w$ has weight at most $B_w(t)$. Denote their common maximum function by $B$.

**Lemma 6.** For all $i\geq0$, $Q_w(i)=Q_v(i)$.

**Proof.** The two seeds have equal prefix counts truncated at $d$. The proof of Lemma 3 shows equality at least through $n$, since $Q_w(i)\leq B(i)\leq d$ there.

For any $m$, take $x$ of length $m$ attaining $S_x(i)=Q_w(i)$ for $i\leq m$ as in Section 2. We claim $vx\in F_w$. Any factor of length $t\leq n$ inside $v$ or $x$ passes the test. For a crossing factor, let its initial and final prefix lengths be $a<N$ and $N+j=a+t$. Its weight equals

$$d_v+Q_w(j)-B(a)=B(N+j)-B(a)\leq B(t).$$

The equality uses $j\leq n$ and the initial agreement. Consequently $d_v+Q_w(m)\leq B(N+m)$, giving $Q_w(m)\leq Q_v(m)$. Interchanging the two seeds in this construction, still testing only lengths up to $n$, gives the reverse inequality.

Write $Q$ for this common function, $D=d_v$ and $\Delta=N-n$. By (1) we obtain the shift identity

$$d+Q(\Delta+i)=D+Q(i)\qquad(i\geq0).\qquad (10)$$

## 7   Separating the remaining pair

Suppose $\Delta>0$. Let $r$ be the first index with $Q(r)=1$. Substituting $i=r-1$ in (10) gives $D>d$, and substituting $i=0$ then gives $\Delta\geq r$. Thus $t=n+r\leq N$ and $S_v(t)=d+1$.

Let $M$ be the first index with $Q(M)=d+1$ and put

$$m=\max\{M,n+2r\}.$$

**Claim.** Either $Q(m)\leq D$ or $\Delta=1$. This is immediate if $m=M$. Otherwise subadditivity applied at lengths $n+r-1$ and $n+r+1$ gives

$$d+Q(m)=B(2n+2r)\leq2d+Q(r+1).$$

If $\Delta\geq2$, monotonicity and (10) give $Q(r+1)\leq Q(\Delta+r-1)=D-d$, proving the claim.

We now show $E_w(m)\subseteq E_v(m)$. The local constraints agree and the caps are identical. If $Q(m)\leq D$, the weight bound ensures (3) for $v$. In the remaining case $N=n+1$, use (3) for $w$ with indices $i+1,j$. For $x\in E_w(m)$, this gives

$$S_x(N+i+j)\leq d+S_x(i+1)+S_x(j)\leq D+S_x(i)+S_x(j)$$

whenever $N+i+j\leq m$. This proves inclusion in both cases.

By (4) we can extend $v$ by $x=0^{m-t}P^{\mathrm{rev}}$, where $P$ is its length-$t$ prefix. This word has $d+1$ ones and its first $m-t$ letters are zeros. Since $m-t\geq r$, condition (3) for $w$ at $i=r$, $j=m-t$ would imply

$$d+1=S_x(m)\leq d+S_x(r)+S_x(m-t)=d.$$

Hence the inclusion is strict. This contradicts equality of the extension counts and leaves $\Delta=0$. Section 3 now gives $w=v$, completing the proof of Theorem 1.

## 8   Formal verification and finite checks

The Lean 4 theorem `Prefix.conjecture18` takes two lists of Boolean values. The assumptions require that each has the form $1z$ and that every contiguous factor satisfies the original prefix comparison. Given unequal input words, the conclusion supplies a positive length at which the extension counts differ.

The formal count filters the set of all binary lists of a prescribed length using prefix normality of the concatenation. Equality of these cardinalities is used through an inclusion principle for finite sets. No ordering of the extension languages or equality of the words’ lengths is assumed.

| Proof step | Lean declaration |
| --- | --- |
| Extension criterion | `Normal.criterion` |
| First divergence | `Same.no_diverge` |
| Marker count | `Barrier.gain` |
| Fixed-weight blocks | `Barrier.blocks` |
| Realizable extensions | `lower_growth` |
| Densest continuation | `Same.rigid` |
| Equal caps | `Same.globalQ` |
| Final inclusion | `Same.equal_length` |

All declarations in the table lie in the namespace `Prefix`.

A separate enumeration found 89 eligible seeds through length seven. All pairs are distinguished by length 14. The last pair, $11111$ and $1111110$, has 7423 extensions each at length 13, then 14594 and 14593 respectively. The enumeration serves as a check on the definitions. The theorem uses no length cutoff.

### References

[1] P. Burcsi, G. Fici, Zs. Lipták, F. Ruskey and J. Sawada. On prefix normal words and prefix normal forms. Theoretical Computer Science 659 (2017), 1–13. [Journal](https://doi.org/10.1016/j.tcs.2016.10.015) · [Definition 5](https://arxiv.org/pdf/1611.09017#page=11) · [Conjecture 18](https://arxiv.org/pdf/1611.09017#page=12).

[2] F. Cicalese, Zs. Lipták and M. Rossi. On infinite prefix normal words. Theoretical Computer Science (2021). [Journal](https://doi.org/10.1016/j.tcs.2021.01.015) · [Greedy extension](https://arxiv.org/pdf/1811.06273#page=5).

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
