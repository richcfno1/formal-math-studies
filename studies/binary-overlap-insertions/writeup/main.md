# Uniform termination of greedy insertions in binary overlap-free words

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Grytczuk, Kordulewski and Pawlik ask whether their binary nonchalant construction for overlap avoidance is infinite. Its standard run stops at length 12. We prove a uniform result for arbitrary starting words and arbitrary choices of insertion gap. If one always prefers $0$ when inserting at either endpoint and both letters work there, at most 92 insertions are possible. The bound drops to 64 when the starting length is at least 28. A finite graph on 24-letter windows controls both ends. The proof, including the finite certificate, is verified in Lean 4.

## 1   The question and its extension

Let the ordered alphabet be $0<1$. An overlap is a factor $aUaUa$, where $a$ is a single letter and $U$ is any word, possibly empty. A word is free if it has no overlap. A gap $p$ is the position after $p$ letters, so a word of length $m$ has gaps $0,\ldots,m$. An insertion is legal if its result is free.

The nonchalant construction [1, §2.1] starts with $0$, takes the rightmost gap allowing any legal insertion, then takes the smaller legal letter there. In Question 14 of [1] the avoided factors are overlaps. We answer that question and study a wider class of runs.

**Endpoint rule.** Start with any free binary word. Choose any gap and any legal letter. At gap $0$ or $m$, choosing $1$ requires that $0$ be illegal at that same gap. Internal gaps have no preference constraint.

**Theorem 1.** Every finite run satisfying this rule has at most $92$ insertions. If the starting length is at least $28$, it has at most $64$ insertions. In particular, every nonchalant run from a free seed reaches a word admitting no legal insertion.

The number of steps is bounded independently of the initial length. The main difficulty is that a long overlap can invalidate a letter that passes every test within a short endpoint window. We identify a local condition that rules out precisely this possibility when a preference decision is needed.

## 2   Which parts of a word need to be inspected?

**Lemma 2.** If a legal insertion is made, the chosen gap has at most four letters on at least one side.

**Proof.** This follows from the stronger Lemma 6 of Mol, Rampersad and Shallit [2]. For a direct check, take five consecutive letters on each side. Their concatenation is a free word of length ten. There are 44 such words. In each, inserting either letter at the middle gap creates an overlap wholly inside the resulting eleven letters. Lean exhausts these cases and restricts a proposed longer insertion to this factor. $\square$

Read the word from either endpoint towards the other. Reversal preserves freeness because it reverses $U$ inside the forbidden pattern. Let $V$ be the first 24 letters in the selected direction. Write $P_j(X)$ for the first $j$ letters of $X$.

**Lemma 3.** Suppose $W$ is free, $V=P_{24}(W)$ has length 24, $0V$ is free and neither letter may legally be prepended to $P_{11}(0V)$. Then $0W$ is free.

**Proof.** An overlap in $0W$ must start at its first position since $W$ is free. Write this prefix as $0U0U0$. Its length is $2|U|+3$. If $|U|<10$ the overlap would be contained in $0V$, contrary to the hypothesis.

Otherwise the prefix $P_{11}(0V)$ consists of the first $0$ and ten letters of $U$. It occurs again starting at the middle $0$ in $0U0U0$. Within $W$, the last letter of the first $U$ precedes this copy. Together they give a free one-letter left extension, a contradiction. $\square$

The condition of Lemma 3 will be called the **forced choice** test. When it succeeds, prepending $1$ violates the endpoint rule. When it fails, the finite graph will allow both letters subject to local legality. Allowing extra moves here is safe because an upper bound on paths in this graph also bounds genuine runs.

## 3   The finite graph

Vertices are the overlap-free binary words of length 24. For each vertex $V$, each $d\in\{0,\ldots,4\}$ and each letter $a$, form $Y$ by inserting $a$ after $d$ letters of $V$. Retain the edge

$$ V\longrightarrow P_{24}(Y) \qquad (1) $$

if $Y$ is free, except that $d=0,a=1$ is discarded when $V$ passes the forced choice test. Repeated edges are counted only once.

**Lemma 4.** There is a map $\rho$ from the vertices into $\{0,\ldots,32\}$ with $\rho(V')<\rho(V)$ on every retained edge.

**Proof by finite certificate.** Start by deleting all sinks and assigning them rank zero. Iterate, assigning rank $j$ to the sinks at round $j$, with the first round numbered zero. The graph has 164 vertices and 189 distinct edges. The last removal occurs at round 32. Eight vertices pass the forced choice test. The numbers left after selected numbers of rounds provide intermediate checks.

| Rounds | Remaining | Rounds | Remaining |
|---|---|---|---|
| $0$ | $164$ | $16$ | $62$ |
| $4$ | $101$ | $20$ | $42$ |
| $8$ | $84$ | $24$ | $25$ |
| $12$ | $74$ | $28$ | $15$ |
| $14$ | $67$ | $32$ | $3$ |

The rank values are stored in `Ranking.lean`. Read a vertex as a binary integer with its first letter in the least significant bit. A decision tree returns the assigned rank. The proof checks the inequalities directly. Its validity is independent of the procedure used to generate the ranks.

To enumerate the states, begin with all free six-letter suffixes and prepend one letter at a time. Only a newly formed prefix can violate freeness. A recursion over the remaining eighteen positions checks the rank bound and every possible move in each final state. The induction `scan_spec` proves that this traversal covers every free word with that suffix. $\square$

## 4   A decreasing quantity for the whole word

Write $W^R$ for the reversal of $W$. When $|W|\geq28$ put

$$ H(W)=\rho(P_{24}(W))+\rho(P_{24}(W^R)). \qquad (2) $$

**Lemma 5.** Under the endpoint rule, each insertion into a free word of length at least 28 decreases $H$ strictly.

**Proof.** By Lemma 2 we may orient the word so the insertion gap has distance $d\leq4$ from the beginning. The first 25 letters after insertion form the word $Y$ in Section 3. This is a free factor of the new word. If $d=0$ and $a=1$, the endpoint rule implies that prepending $0$ to the entire old word is illegal. Lemma 3 shows that the forced choice test fails. Thus (1) is an edge in all cases, and the rank at this end decreases.

There are at least $28-4=24$ old letters on the other side of the insertion. The opposite window is therefore unchanged, even if the two old windows overlap. Reversing the orientation interchanges the two summands in (2). This proves the lemma. $\square$

**Proof of Theorem 1.** Since each rank lies between 0 and 32, we have $0\leq H(W)\leq64$. For shorter words define $H(W)=28-|W|+64$. This extends strict decrease through the transition from length 27 to length 28. Every move lowers a nonnegative integer initially at most 92. This proves both bounds.

For the nonchalant algorithm, whenever an insertion is possible there is a largest legal gap and a smallest legal letter there. These choices are unique and satisfy the endpoint rule. Induction on $H$ produces a terminal run from any free seed. $\square$

The bounds concern the number of successful insertions. They make no claim about the running time of checking an individual insertion. A graph path may contain locally allowed moves that fail a longer comparison in an actual word. In particular, the rank bound need not be sharp for genuine runs.

## 5   The standard initial letter

**Corollary 6.** The answer to Question 14 of [1] is negative. Starting at $0$, exactly eleven insertions are made. The successive words are the nonempty prefixes of

$$ 001001100100. \qquad (3) $$

For a short independent check, append the next letter of (3) at each step. Every resulting prefix is free. At lengths $2,5,6,9$, where the next letter is $1$, appending $0$ would end in $000$ or another overlap. Since the last gap always works until length 12, no earlier gap can be preferred. At length 12, checking all 13 gaps and both letters leaves no legal insertion.

The extremality of the specific word (3) was already recorded in [2, proof of Proposition 13]. We include the direct verification to tie the exact initial condition and letter order to the journal question. The main result of these notes is the bound for arbitrary seeds and arbitrary internal choices.

## 6   Formal verification

| Lean declaration | Content |
|---|---|
| `check_spec` | Executable test equals factor avoidance |
| `forced_free` | Lemma 3 for words of arbitrary length |
| `certificate` | Verified rank test for all six-letter suffixes |
| `steps_le` | At most 92 moves under the endpoint rule |
| `large_steps_le` | At most 64 moves from length 28 onwards |
| `all_seeds` | Existence of a terminal greedy run |
| `exact_standard` | Exact run and terminal word |

The theorem `Overlap.question14_negative` rules out the infinite run. The graph statistics were checked independently in Python. Lean requires only a valid bounded rank and its strict decrease on every necessary transition.

### References

[1] J. Grytczuk, H. Kordulewski and B. Pawlik. Squarefree extensions of words. Journal of Integer Sequences 24 (2021), Article 21.8.7. [Rule, p. 3](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=3) · [Question 14, p. 11](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=11).

[2] L. Mol, N. Rampersad and J. Shallit. Extremal overlap-free and extremal β-free binary words. Electronic Journal of Combinatorics 27 (2020), P4.42. [Journal](https://doi.org/10.37236/9703) · [Lemma 6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p42/pdf/#page=3) · [Proposition 13](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p42/pdf/#page=6).

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The companion `scripts/graph.py` also compares the reconstructed rank expression with `lean/Ranking.lean`. The computation is separate from the [formal verification](../README.md).
