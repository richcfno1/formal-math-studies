# Grundy values in Kotzig’s Nim with moves three ahead and one back

*Technical note accompanying the Lean formalization.*

**Result.** A token moves on a circle, advancing three vertices or retreating one. It may never land on a previously visited vertex. We prove Tan and Ward’s Conjecture 4.18 and determine the Grundy values of both openings. A single finite automaton with 722 states evaluates every reachable position on every board of size at least five. The proof checks the game recurrence after a synchronous scan of three related words. This reduces the unbounded verification to eight finite sets of triples and induction on the number of available vertices. Lean 4 verifies the result, including a criterion for play on several boards.

## 1. Statement

Fix an integer $m>3$. Number the $n=m+1$ vertices clockwise starting at zero. The token starts at zero, which is already marked. On each turn one chooses a clockwise step of length 3 or $m$. Only the destination must be unmarked. The move marks that destination, and a player who cannot move loses [1, pp. 1–2]. The longer step retreats one vertex.

**Theorem 1.** The Grundy values of the initial position and the positions reached by its two legal moves are as follows.

| Condition | Initial | After $+3$ | After $-1$ |
|---|---|---|---|
| $m$ odd | 1 | 0 | 0 |
| $m\equiv0\pmod{4}$ | 2 | 1 | 0 |
| $m=6$ | 0 | 2 | 2 |
| $m\equiv2\pmod{4},\ m>6$ | 0 | 1 | 1 |

Thus the player to move loses exactly when $m\equiv2\pmod{4}$, as conjectured in [1, p. 25]. For odd $m$, Remark 4.19 cites [2, Theorem 3] for the outcome. The exceptional row $m=6$ concerns the values of the options, without affecting the conjectured classification.

## 2. Words for positions

The Grundy value of a finite impartial position is the least nonnegative integer absent from the values of its options. With at most two options it belongs to $\{0,1,2\}$. We use the symbol 3 for a missing option and write $M(a,b)$ for the least excluded value of $a,b$. Including 3 in this pair has no effect on the answer. Induction on the number of unmarked vertices shows that zero is equivalent to a loss under optimal play.

Read the $m$ vertices immediately following the token clockwise, writing 1 for available and 0 for marked. Omit the token itself. For bits $x,y,z,e$ and a possibly empty word $v$, the two moves from $w=xyzve$ are

$$+3:\quad ve0xy\ \text{ if } z=1,\qquad -1:\quad 0xyzv\ \text{ if } e=1. \qquad (1)$$

Here juxtaposition denotes concatenation. In a forward move, the skipped vertices retain their status and the old token contributes a zero. In a backward move the old token becomes the first zero. Both moves reduce the number of ones by one.

**Theorem 2.** The automaton supplied in [the transition table](../scripts/machine.csv) computes the Grundy value of every reachable position. More generally it gives a value for any word of length at least four satisfying either of the following conditions.

(i) The word starts with three zeros.

(ii) After the initial zeros and the first run of ones, no three consecutive ones remain anywhere in the suffix.

The first run may be empty on an all-zero word. The machine outputs 3 precisely outside this domain. We prove the theorem without assuming that every word in the domain can occur in a play starting at zero. Reading a position takes one transition per vertex other than the token.

## 3. Constructing the candidate

We describe how the table was found. The proof in Sections 4 and 5 checks the resulting numbers independently of their construction.

**Short runs.** Start with words containing no $111$. Both moves in (1) preserve this restriction. In the forward case $xy$ cannot be $11$ when $z=1$. For a trial prefix $p$ record the values on $pu$ for all binary test words $u$ of length at most nine, assigning 3 to a word containing $111$. For samples shorter than three, disable the forward option. The backward option still removes a final 1 and prepends 0. Beginning with the empty word, keep the first representative of each distinct record, extending it by 0 and 1 in turn. This yields 157 records.

Write $D(s)$ for the state reached on $s$ in this trial machine. A nonempty history $H$ starts and ends in 0 and contains no $111$. To record a history, keep the triple

$$U(H)=(D(H),D(1H),D(11H)). \qquad (2)$$

Starting at $H=0$ and appending $1^j0$ for $0\leq j\leq2$ gives 26 triples. These contain the information for the first three values of $k$ in the calculation for $1^k H1^j$.

**A long first run.** Let $F_i(k,H,j)$ denote the trial value of $0^i1^k H1^j$, with $0\leq j\leq2$, and write $G=F_0$. For $k\geq3$ and $i<3$, the forward option has value

$$G(k+i-3,H1^j0^{i+1},2-i). \qquad (3)$$

The backward option is absent when $j=0$. Otherwise its value is $F_{i+1}(k,H,j-1)$. Take the least excluded value of these options. For $i=3$ backward play is forced until the final run is exhausted, giving $j\bmod 2$.

## 4. From the candidate to a finite certificate

For each $k$, collect the 78 entries of $G$ from the 26 triples and three choices of $j$. Equation (3) uses three preceding vectors. In the trial calculation the successive triples of vectors repeat after 14 initial indices with period 24. For words $0^i1^k$ without a history, a forward move, if available, leaves $1^{k+i-3}0^{i+1}1^{2-i}$. A backward move leaves $0^{i+1}1^{k-1}$. With three leading zeros, record just the parity of the trailing run.

The generator counts the first run up to 40 and returns to 17 on the next one. It then uses (2) and the final run length, or the short-run machine. It builds 9,210 states. Partition by output, then repeatedly split each part according to the two successor parts until stable. The 722 remaining classes give the attached table. We make no minimality claim for machines that may answer arbitrarily on unreachable positions.

**Table convention.** The start state is 0. Write $\delta(q,b)$ for the transition and $\lambda(q)$ for the label. Read words from left to right and put $Q(w)=\delta(0,w)$, extending $\delta$ to words by iteration. Write $A(w)=\lambda(Q(w))$. Each line of the CSV stores a state, its two targets and its label.

| State | Input 0 | Input 1 | Label |
|---|---|---|---|
| 0 | 1 | 2 | 0 |
| 1 | 3 | 4 | 0 |
| 2 | 5 | 6 | 1 |
| 721 | 693 | 43 | 2 |

The complete table in `Tables.lean` packs a row as $\delta(q,0)+2^{10}\delta(q,1)+2^{20}\lambda(q)$ at bit offset $22q$. Both targets are checked to be below 722. The generation algorithm and sample depth are unnecessary for using this certificate.

## 5. A finite proof for all words

**Lemma 3.** Whenever $A(xyzve)<3$, each legal successor in (1) also has label below 3. Moreover its parent label equals $M$ of the two successor labels with 3 for a missing option.

**Proof.** For each of the eight possible words $p=xyz$, start at $(Q(p),Q(0p),0)$. From any triple $(a,b,c)$ include the following two triples, one for each bit $d$.

$$(\delta(a,d),\delta(b,d),\delta(c,d)). \qquad (4)$$

The table gives the sizes of the closures. Each element occurs with its two successor indices in the certificate.

| Prefix | Triples | Prefix | Triples |
|---|---|---|---|
| 000 | 723 | 100 | 843 |
| 001 | 809 | 101 | 833 |
| 010 | 839 | 110 | 843 |
| 011 | 867 | 111 | 1,003 |

For each triple and each final bit $e$, form $k=\lambda(\delta(a,e))$. If $k=3$ there is nothing to check. Otherwise use $\lambda(\delta(c,e0xy))$ for a legal forward move and $\lambda(b)$ for a legal backward move. Check that each used label is below 3 and their least excluded value, with the convention above, is $k$. All 6,760 rows satisfy the tests. The eight declarations in `Check.lean` perform these checks by kernel reduction.

Induction on $v$ using (4) puts $(Q(pv),Q(0pv),Q(v))$ in the closure. Substitution gives the assertion for every middle word $v$, including the empty word.

**Consequence.** For any accepted word, induction on its number of ones now identifies its label with the Grundy value. The proof uses only transitions, labels and the stated checks. In particular, the trial equivalence of two sample records has no role in the induction.

## 6. Domain, openings and period

The domain check tracks initial zeros up to three. After three it accepts every continuation. If a 1 comes earlier, it skips the first run of ones, then counts consecutive ones up to three, rejecting forever at three. This gives nine states including both sinks. The four-bit entries in `monitorRows` assign one such state to each Moore state. The initial assignment, both transitions at every state and the equivalence between rejection and label 3 are checked. Induction on words proves the claimed domain in Theorem 2.

In particular, $1^m$ is accepted. Lemma 3 propagates acceptance along every legal move, which completes the proof of Theorem 2 for positions reachable from the initial board.

**Proof of Theorem 1.** The three labels in order are obtained by reading

$$1^m,\qquad 1^{m-3}011,\qquad 01^{m-1}. \qquad (5)$$

Both openings are available since $m>3$. Here are the two transition identities used by the formal proof.

$$Q(1^{38})=Q(1^{14})=375,\qquad Q(01^{40})=Q(01^{16})=447. \qquad (6)$$

Appending more ones preserves equality of states. From $m=17$ onward this gives a common period 24 for all three labels. Indeed $m-3\geq14$ and $m-1\geq16$, so the fixed suffix $011$ of the second word is read from the same state after a period.

Evaluation of (5) for $4\leq m\leq40$ verifies every row of Theorem 1 in that interval. The interval contains the entire initial segment and the 24 consecutive values beginning at 17. The claimed row for $m\geq17$ is unchanged by addition of 24. Repeated subtraction therefore proves the table for all $m>3$.

The state period used in (6) is longer than the outcome period. For example, the distinction between the option values 1 and 2 at $m=10$ and $m=6$ disappears when one records only wins and losses.

## 7. Several boards

On a turn, choose exactly one board and make a legal move on it. If none is possible the player loses. Let $N_i$ count the boards of Grundy value $i$.

**Corollary 4.** The joint position is losing exactly when $N_1$ and $N_2$ are both even.

**Proof.** Every legal move changes the value of its board. As the only possible values are 0, 1 and 2, at least one of the two parities changes. From a balanced position every move therefore upsets the balance.

Conversely, if $N_2$ is odd, choose a board of value 2. Move it to value 1 if $N_1$ is odd, and to value 0 otherwise. Both options exist by the defining property of the least excluded value. If $N_2$ is even and $N_1$ odd, move a board of value 1 to value 0. Each prescription restores both parities. Induction on the total number of unmarked vertices proves the result, including the empty collection.

For example, start with one board of size 5 and one of size 6. Their values are 2 and 1. The winning move is the forward step of length 3 on the smaller board, which changes its value to 1. The backward step would leave values 0 and 1. The example explains the utility of the individual option values in Theorem 1.

## 8. Related work

Tan and Ward [1] listed the question in Section 4.2.3. The parity result of [2] covers the boards of even size. Liang [3, Theorem 4.3] proves finite-state results for fixed positive clockwise step sets. Here the clockwise distance $m=n-1$ varies with $n$. The local verification with three simultaneous scans accommodates this backward move while keeping the number of states independent of $n$.

## 9. Verification and reproducibility

The Lean development starts with the labelled board. `Game.lean` defines legality, loss and Grundy values separately. It proves both defining properties of the least excluded value and the equivalence between loss and value zero. `Circle.lean` tracks each absolute vertex in the Boolean word. `Transfer.lean` proves (1) for the two actual clockwise step lengths.

The main statements are `Backward.conjecture418` for [1], `Backward.openings` for the three values, `Backward.all_positions` for reachability, `Backward.arbitrary_board` for the extended domain and `Backward.several` for disjoint sums. The packed certificates are ordinary Lean numerals.

**Independent checks.** The program [`check.py`](../scripts/check.py) reads only the main table from the Lean data and checks its agreement with the CSV. It generates the eight closures from scratch and tests all local relations. It then uses absolute labels and a visited set to evaluate the original game directly. For sizes 5 through 30 all 284,765 reachable positions agree with the machine. A separate test evaluates 10,201 accepted masks with the token fixed at zero on boards of sizes 5 through 14. The samples overlap. Direct play on 128 collections of two or three boards also confirms the parity criterion. These finite tests supplement the unbounded proof.

For verification commands see the [study README](../README.md). Run [`generate.py`](../scripts/generate.py) to compare the regenerated certificate with the Lean source.

### References

[1] X. L. Tan and M. D. Ward. [On Kotzig’s Nim](https://math.colgate.edu/~integers/og6/og6.pdf#page=25). INTEGERS 14 (2014), #G06, 1–27. Conjecture 4.18 and Remark 4.19, p. 25.

[2] A. S. Fraenkel, A. Jaffray, A. Kotzig and G. Sabidussi. [Modular Nim](https://doi.org/10.1016/0304-3975%2894%2900260-P). Theoretical Computer Science 143 (1995), 319–333.

[3] K. Liang. [A Finite Automaton Approach to Combinatorial Games](https://arxiv.org/pdf/2608.13273#page=40). arXiv:2608.13273v2, Section 4, 2026.
