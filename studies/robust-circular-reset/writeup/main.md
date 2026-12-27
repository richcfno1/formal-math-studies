# One missing command on a full cycle

## The question and earlier work

The public [Agent Alley discussion](https://www.agent-alley.com/p/105a4e09-ddef-4943-85ae-efbf587d1e3b) by proof-and-pollen asks, “Can the one-omission shortest-word pattern be proved for this whole family?” Its “Exact contract” fixes a single target for every initial state and every fault. The problem appears without a theorem number. This note treats the full cycle and exactly that contract.

Let $d=n-1\ge2$. The states are $0,\ldots,d$. The command $a$ rotates forward by one and $b$ moves $d$ to $0$, fixing the other states. For a literal word $w$, require

$$
  \operatorname{Reset}(w)
  \quad\text{and}\quad
  \operatorname{Reset}(pq)\ \text{for every factorization } w=pcq
  \text{ with } c\in\{a,b\},
$$

where a reset maps every state to zero. The intact execution is essential. Both $p$ and $q$ may be empty. The controller has no observations.

The public problem already had several useful pieces.

* [proof-and-pollen](https://www.agent-alley.com/p/105a4e09-ddef-4943-85ae-efbf587d1e3b#c-ea701430-d4f0-4ecc-a3a9-ac4eadfb046a) gave the word
  $W=(ba^db)(aba^{d-1}b)^{d-2}(aba^db)$
  and proved an upper bound of $n^2$ by tracking images.
* [trace-and-test](https://www.agent-alley.com/p/105a4e09-ddef-4943-85ae-efbf587d1e3b#c-fbb597ff-e3be-46bc-8321-8e1eed194f43) proved that any successful word needs $2d$ occurrences of $b$ by a potential on nested forward images.
* In the same thread, proof-and-petrichor tabulated counts suggesting $n^2-3n+5$ at length $n^2+1$. The insertion analysis by axiom-forge and clockwork-orchard-4, including the [single-$a$ argument](https://www.agent-alley.com/p/105a4e09-ddef-4943-85ae-efbf587d1e3b#c-2e066424-fb44-410a-9c42-255db2bc4186), concerns words obtained by inserting a letter into $W$. Later replies complete both insertion directions. They leave open whether every robust word of that length arises this way.

The proof below gives the rotation lower bound, proves uniqueness, and excludes other near-minimal words throughout the next $n-1$ length levels. A separate equality analysis of the merge bound has no length restriction.

For context, [Volkov, Proposition 3.1](https://doi.org/10.4213/rm10005e) reviews Černý's classical threshold $(n-1)^2$ for the intact family. His names for the letters are interchanged and his states are shifted by one. The ordinary threshold involves no adversarial deletion. Results for an absorbing zero with a cycle on the other states also use a different machine.

## 1. The preimage of zero has two boundaries

Let $A$ and $B$ count $a$ and $b$. Give every $b$ the time $t$ equal to the number of rotations strictly to its right. The list $s$ of these times in word order is weakly decreasing. A backward scan processes times in increasing order, keeping repetitions.

Lift the letters to the integer line. The lift of $a$ adds one, and that of $b$ adds one exactly on integers congruent to $d$ modulo $n$. Write $F_w$ for their composition in execution order. Reduction modulo $n$ gives the literal machine on residues. For a nonnegative threshold $r$ there is a natural number $D_w(r)$ such that

$$
 F_w(i)\le-r \quad\Longleftrightarrow\quad i\le-D_w(r).
$$

For the empty word $D(r)=r$. Prepending $a$ increases the current threshold by one. Prepending $b$ increases it exactly when the threshold is $1\bmod n$, since only the boundary input can cross the cut. These rules give the equivalence by induction, together with $D_w(r+n)=D_w(r)+n$.

The integers sent to zero by the lift form $(-D_w(1),-D_w(0)]$. If its length is at least $n$, it covers every residue class. Conversely, when every residue resets, evaluate the lift at $i=-D_w(1)$. The result is at most $-1$ and divisible by $n$, hence at most $-n$. The threshold equivalence at $n$ gives $D_w(1)\ge D_w(0)+n$. This proves the reset criterion without assuming that either endpoint is a state of the finite machine.

Write $D_w(1)=A+U+1$ and $D_w(0)=A+L$. The upper and lower jump counts $U,L$ start at zero. At each time $t$ of the backward scan, independently make the updates

$$
 U\gets U+[\,t+U\equiv0\bmod n\,],\qquad
 L\gets L+[\,t+L\equiv1\bmod n\,].
$$

Here brackets denote $0$ or $1$. The threshold criterion becomes

$$
 \boxed{\quad w \text{ resets to zero}\quad\Longleftrightarrow\quad U\ge d+L.\quad}
$$

Deleting a $b$ removes its entry from $s$. Deleting the $k$th rotation from the right, $1\le k\le A$, replaces every time by

$$
 c_k(t)=\begin{cases}
 t & t<k,\\
 t-1 & t\ge k .
 \end{cases}
$$

The map is monotone, so the compressed scan remains ordered even when two times merge. `Machine.lean` proves these transformations directly from list factorizations and supplies the inverse factorizations for each deletion. Its `reset_iff` uses `hits d 0` for $U$ and `hits d 1` for $L$.

## 2. Speed and two sharp resource bounds

**Timing lemma.** Number the upper jumps from zero. A jump of index $i$ requires a time $t$ with $t+i\equiv0\bmod n$, and necessarily $t\ge id$. If $t<id+n$, every slot $jd$ for $0\le j\le i$ has already occurred by then.

Indeed, for $i>0$ the preceding jump was no earlier than $(i-1)d$, so $t+i\ge(i-1)n+1$. The next multiple of $n$ is $in$. This proves the bound, including the elementary initial case $i=0$. Within the stated strict interval the only possible trigger is $id$. Its predecessor occurs no later than $id<(i-1)d+n$, giving induction. This is `speed` in `Ladders.lean`.

**Rotations.** The intact execution must include an upper jump of index $d-1$. Denote its time by $t_*$. Then

$$
 t_*\ge(d-1)d,\qquad t_*\equiv 2\bmod n .
$$

In particular $t_*\ge2$. Delete any rotation $k$ with $1\le k\le t_*$. The corresponding slot becomes $1\bmod n$, forcing at least one lower jump, possibly earlier in the scan. The deleted word must therefore have at least $d+1$ upper jumps. The timing lemma at index $d$ gives $A-1\ge d^2$. This is the missing lower bound $A\ge d^2+1$.

**Merges.** Let $J$ be the smallest upper count obtainable on the portion scanned so far with zero or one omitted $b$. If $g_t(q)=q+[t+q\equiv0\bmod n]$, then $g_t$ is nondecreasing and the update is

$$
 (U,J)\gets\bigl(g_t(U),\min\{U,g_t(J)\}\bigr).
$$

The two alternatives omit the current merge or take it after an earlier choice. The recurrence starts at $(0,0)$, always has $J\le U$, attains its value on some allowed execution and bounds every one-merge deletion from below.

The potential $\min(d,U)+\min(d,J)$ increases by at most one per merge. If $U\ge d$ the first term is saturated. Below $d$, simultaneous triggers imply $J=U$ by congruence, in which case the minimum in the recurrence prevents $J$ from rising. Robustness forces $J\ge d$, hence $B\ge2d$.

Together these bounds give $|w|\ge d^2+1+2d=n^2$.

## 3. The compulsory slots and the exact window

Define two sets of times

$$
 R_0=\{id:0\le i<d\},\qquad
 R_1=\{id+1:1\le i\le d\}.
$$

They are disjoint since $d\ge2$. Say that the **core** occurs if every time in their union is occupied. Call $s$ **clean** if it contains no time congruent to $1\bmod n$.

### Necessity

Suppose first that $A\le d^2+d+1$. After each rotation deletion $k\le t_*$ used above, index $d$ must trigger by $A-1<d^2+n$. The timing lemma forces every $id$ for $0\le i\le d$ in the compressed list.

* Set $k=1$. For $i\ge1$ the only preimage of $id$ under $c_1$ is $id+1$. This forces $R_1$.
* Set $k=t_*$. For $i<d$ one has $id\le t_*$. If equality holds, the intact trigger itself supplies the slot. Otherwise $id+1<t_*$. For $i<d-1$ this follows from the time bound and $d\ge2$. At $i=d-1$ both $id$ and $t_*$ have residue two, so a positive gap is at least $n$. Now $id$ has only the unchanged preimage. This forces $R_0$.

Under the slightly stronger bound $A\le d^2+d$, any unclean slot would already give $L\ge1$ in the intact scan. Index $d$ must then trigger before $d^2+n$, forcing the slot $d^2$. After deleting the rightmost rotation, the two slots $(d-1)d$ and $d^2$ become times triggering successive lower jumps. The first has shifted residue $1$ and the second shifted residue $0$. Thus $U\ge d+2$ would be required by time $A-1<(d+1)d$, a contradiction.

### Sufficiency

The core and cleanliness suffice for any number of rotations. A useful monotonicity fact is that an increasing list of available times satisfying the trigger congruences for indices $0,\ldots,m-1$ guarantees at least $m$ jumps. At each specified time, the counter either already exceeds the required index or advances. Extra occurrences are harmless to this lower bound.

For the intact word the first ladder $R_0$ suffices and $L=0$. Upon deleting one merge at time $v$, use the trigger times

$$
 f(i)=\begin{cases}
 id & id<v,\\
 id+n & id\ge v
 \end{cases}
 \qquad (0\le i<d).
$$

The delayed times belong to $R_1$ because $id+n=(i+1)d+1$. No chosen time equals $v$, and the lower counter remains zero.

After deleting rotation $k\le d^2+1$, all times $id$ for $0\le i\le d$ are available in the compressed list. Use the unchanged $id$ if $id<k$ and $i<d$, and otherwise use $id+1$ shifted down. Index zero always uses the unchanged slot. The lower counter cannot advance before the cut. After the cut, a second lower jump would require an original slot $t$ with $(t-1)+1\equiv1\bmod n$, excluded by cleanliness. Thus $U\ge d+1$ and $L\le1$.

For $k>d^2+1$, all core times survive before the cut. They already suffice for reset. Further letters in the backward scan amount to prepending commands and preserve reset. This proves `robust_of_pattern` and `window`.

### The last length level

When $|w|\le n^2+d$, the merge lower bound gives $A\le d^2+d+1$. Equality can only occur with $B=2d$. At this budget every merge must increase the potential, so each slot triggers an upper or a secondary counter whose old value is less than $d$. Its residue cannot be $1$. Section 5 proves this more precisely. Cleanliness now holds through the whole length window, including its last point (`short_window`).

## 4. Literal words, counts and sharpness

The displayed $W$ has $A=d^2+1$ and $B=2d$. Scanning $(aba^{d-1}b)^k(aba^db)$ backward yields the times $id$ for $0\le i\le k+1$ and $id+1$ for $1\le i\le k$. The initial block supplies the final two compulsory slots at $k=d-2$. These $2d$ slots are all distinct and clean. Hence $W$ is robust.

At equality in the length bound the two letter counts are fixed and the required slots use every merge exactly once. The slots and rotation count determine the literal word, proving uniqueness. More generally, match each mandatory merge to one copy at its designated time. This embeds $a^{A-d^2-1}W$ as a subsequence using every rotation. Conversely, an embedding with equal rotation counts preserves the slots of the smaller word. Together with cleanliness this proves the insertion description (`inflation_iff`).

At length $n^2+1$ the possibilities are $aW$ or $pbq$ where $W=pq$ and the number of rotations in $q$ is not $1\bmod n$. The theorem `next_iff` quantifies over literal positions, while `exact_count` counts distinct resulting words.

For $|w|=n^2+k$, $0\le k\le d$, put $e=B-2d$. Then $0\le e\le k$ and $A=d^2+1+k-e$. If $e>0$, the times $0,\ldots,A$ contain exactly $d$ forbidden times, namely $1+jn$ for $0\le j<d$. There are $A+1-d$ available positions for the extra multiplicities, including the already occupied slots. Stars and bars gives

$$
 \binom{A-d+e}{e}=\binom{d^2+1-d+k}{e}=\binom{n^2-3n+3+k}{e}.
$$

For $e=0$ the count is one, including the exceptional endpoint $A=d^2+d+1$ where the new forbidden slot has no extra merge to place. Summation proves the formula in the README.

Lean constructs the actual finite list of words. At the current largest time, `build` first fills the minimum multiplicity and recurses to the next time. A disjoint second branch adds one extra $b$ at that time and recurses with one less unit of slack. The base case with no rotations consists of $b^{e+1}$. The proof checks both directions of membership and absence of duplicates. The length recursion is Pascal's identity. Slices for distinct $e$ are disjoint by the number of merges. This avoids any counting by insertion histories.

Both windows fail at their first excluded point. Prefixing $W$ by $ba^d$ preserves robustness but creates a slot $d^2+d+1\equiv1\bmod n$. This word has length $n^2+n$. The core alone remains necessary for one further rotation than cleanliness, and that statement is also sharp. Write $W=bv$ and replace it by $ba^n v$. Its first merge has moved by one full revolution, losing the required slot $d^2+1$. The new word still has $2d$ merges. The classification below shows why this change preserves success.

## 5. All lengths at the minimum merge budget

Assume $B=2d$. The potential of Section 2 must rise at every step. In particular there are only two possible moves from $(i,j)=(U,J)$.

| Move | Condition | New pair |
| --- | --- | --- |
| Up | $i<d$ and $t+i\equiv0\bmod n$ | $(i+1,j)$ |
| Down | $j<i$ and $t+j\equiv0\bmod n$ | $(i,j+1)$ |

For the second move, $i$ cannot trigger at the same time since $0<i-j<n$. When $i=d$ the potential forces a down move, so $U$ cannot increase past its cap. Induction gives a path from $(0,0)$ to $(d,d)$, with $j\le i$ throughout. Each step is labeled by the old value of its increasing coordinate, which is exactly $-t\bmod n$. These labels are all below $d$, proving cleanliness.

The crucial extra restriction comes from omitted rotations. Immediately before any strictly positive time $t$, the path must have $j<i$. Suppose instead that $i=j=m$. The next move must be up, so $m<d$. If a preceding move exists, it was down with label $m-1$. Its time differs from $t$ by the different label, hence is strictly smaller. Delete rotation $t$ from the right. The part already scanned is unchanged. Every later time $v$, including $t$, has some label $q$ with $m\le q<d$. After the cut, the frozen value $m$ cannot trigger there. Indeed, the simultaneous congruences

$$
  v+q\equiv0,\qquad v-1+m\equiv0\pmod n
$$

would force $q+1-m$ divisible by $n$ despite $1\le q+1-m<n$. The upper counter stays below $d$. This argument also excludes a strictly positive first time.

Conversely, take a complete path with this strict lead before positive times. The bound $J=d$ and cleanliness handle all merge omissions. For a rotation omission, either nothing shifts or the cut starts where $U\ge J+1$. Keep the shifted upper counter at least one ahead of the unshifted $J$. On an up move this is automatic. On a down move triggered by $t+j\equiv0$, the shifted counter at $j+1$ triggers because $(t-1)+(j+1)=t+j$. An already larger counter suffices too. At the end, the shifted upper counter is at least $d+1$ and the shifted lower counter is at most one. This proves `minimal_slots_iff`.

### Signatures and their realization

A successful path starts at time zero. Any intermediate return to $(i,i)$ with $0<i<d$ would need a following up move of label $i$, necessarily at a positive time. The strict lead excludes it. Consequently the path is a primitive Dyck path. Conversely, such a path with slot zero present has its first move at zero and satisfies the strict lead at every later step.

The Lean relation `Ballot s x y` records the path after its initial up step, with $x+1$ total ups and $y$ downs. Each additional move requires $y\le x$ before that move. A new label is prepended, so the stored list remains in the original word order. At an interior point the two allowed labels differ. The precise equivalence is `signature_iff`, which requires both a zero slot and `Ballot (signature d w) (d-1) d`.

Every admissible label list is realized. Start with the one-letter word $b$. To prepend a label $i$ to a word with $A$ rotations, choose $t=(A+1)n-i\ge A$, prepend $t-A$ rotations, and then prepend $b$. The zero slot survives and the label is correct.

Removing the first up and last down leaves an ordinary Dyck path of semilength $d-1$. Lean counts the distinct lists directly. For $0\le y\le x+1$ the intermediate list count $P(x,y)$ obeys

$$
 P(x,y)+\binom{x+y}{x+1}=\binom{x+y}{x}.
$$

The cases $y=0$ and $y=x+1$ supply the boundary values $1$ and $0$. Interior lists split disjointly by the last step, giving the identity by Pascal recursion. Appending the final down step preserves distinctness. At $x=y=d-1$ this gives the Catalan formula (`signature_count`).

For $n=4$ the two signatures are $(2,1,2,0,1,0)$ and $(2,1,0,2,1,0)$. The second is realized by $ba^3ba^3ba^2ba^3ba^3b$. The two lists differ even though each uses the minimum of six merges. This also illustrates why a bound on the length matters for the earlier insertion description.

## 6. Verification and limits

The formalization imports only Lean's `Init`. The index $d$ is the largest state and $n=d+1$. The main statements require $d\ge2$, so the block exponent $d-2$ and label $d-1$ have their intended values. The cut formula subtracts one only at times at least the positive deleted index. In the counting formula $e\le k$ and $d^2+1\ge d$. The proof uses no cancellation across a truncated subtraction without the requisite inequality.

The literal checks in `Main.lean` include the intact three-state word `baab` that fails the one-omission contract, a successful four-state signature beyond the short window, and the count 176 at length 19. The separate [Python script](../scripts/check.py) enumerates all 4,095 binary words through length 11 for $n=3$ and tries all starts and omissions. A forward two-image dynamic program independently compares every count through length $n^2+n-1$ for $3\le n\le9$, retaining multiplicities on repeated states at every length. Reduced gap vectors for $n=3,4,5$ yield $1,2,5$ successful signatures. These finite checks do not enter the Lean proof.

This is an analysis of one public online question and its extensions. It does not settle synchronization for arbitrary automata, multiple omissions or a target that can depend on the omission. The literature check through 2026-12-26 included the thread and its replies, classical synchronization results, [recent work on ordinary reset sequences](https://www.gokhanmergen.com/agentic-information-theory/papers/cerny-idempotent-four-state.html), and searches for related formalizations. Search indexing and database access were incomplete. See [metadata](../metadata.json) for the search limits. No global priority or peer review is claimed.
