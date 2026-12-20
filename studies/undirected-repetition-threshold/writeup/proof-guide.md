# Proof guide for the undirected repetition threshold

These notes expand the [main argument](main.md). Each part uses its own local notation and equation numbers.

## Sharp finite lower bound

The source is J. D. Currie and L. Mol, [The undirected repetition threshold and undirected pattern avoidance, Theorem 3, pp. 5–6](https://arxiv.org/pdf/2006.07474#page=5). The proof in [`URT/Lower.lean`](../lean/URT/Lower.lean) uses two overlapping-window rules, which work uniformly from $k=4$ onward.

For a $k$-letter word $u$ indexed from zero, `Hit u n` means that the first $n$ positions contain two equal or mutually reversed length-$r$ blocks at starts $i$ and $i+p$, with $1\le r\le p$ and $p\le (k-2)r$. The total length of the factor is $p+r$. The last inequality is equivalent to $(p+r)/p\ge (k-1)/(k-2)$ for $k\ge4$.

### Two rules suffice

Suppose the first $k+4$ letters have no such repetition with $r\le2$. Equal letters are then separated by at least $k-1$ positions. For $0\le i\le4$ let $R_i$ mean that $u_i=u_{i+k-1}$.

1. Two consecutive $R_i,R_{i+1}$ cannot both hold. They would give an ordinary repetition with $r=2$ and $p=k-1$.
2. For $0\le i\le2$, at least one of $R_i,R_{i+2}$ holds. Otherwise, the $k$ letters starting at $i$ are all distinct and exhaust the alphabet. The letter at $i+k$ must be one of the first two. The next letter at $i+k+1$ could only come from the first three, and the third possibility is exactly $R_{i+2}$. These two new letters are distinct. They give the first two letters in some order, a forbidden direct or reverse repetition with $r=2$ and $p=k$.

Both spacings are at most $2(k-2)$. If $R_i$ fails at $i=0$ or $1$, rule 2 forces $R_{i+2}$. Rule 1 then excludes $R_{i+1}$, and rule 2 forces $R_{i+3}$, a contradiction. Thus $R_0$ and $R_1$ both hold, contradicting rule 1. This proves `URT.prefix_lower`, from which `URT.lower` follows by forgetting the prefix and arm-length bounds.

### Why the length cannot be shortened

Use the prefix $0,1,\ldots,k-2$ followed by $0,k-1,1,3$ for $k\ge5$. For $k=4$ use $0,1,2,0,3,1,0$. The equal-letter position pairs are

$$ (0,k-1),\quad (1,k+1),\quad (3,k+2), $$

and also $(0,6)$ for $k=4$. All spacings exceed $k-2$. No two pairs have both coordinates advancing by one. The only case with the first coordinate advancing by one and the second decreasing by one consists of $(0,6),(1,5)$ at $k=4$. For $r=2$ this gives $p=5>4$. For $r\ge3$ it would require a third pair $(2,4)$, which does not exist.

Hence there is a prefix of length $k+3$ avoiding every allowed arm length. Together the statements give `URT.prefix_exact`, the equivalence between universal occurrence in the prefix of length $n$ and $n\ge k+4$. All arguments use only `URT.Basic` and Lean Std.

## Construction for k at least 22

The target is [Currie and Mol, Conjecture 1](https://arxiv.org/pdf/2006.07474), [published article](https://www.sciencedirect.com/science/article/pii/S030439752100147X). The threshold compares length r of the repeated or reversed part with displacement p by (k−2)r ≤ p. These are nonoverlapping blocks with 1 ≤ r ≤ p. See [the basic definitions](../lean/URT/Basic.lean). The unrestricted upper-bound problem for k ≥ 22 was also listed as [open](https://jig.so/p/3). The lower bound admits a proof using only repeated blocks of length one or two. The range 4 through 21 is Theorem 5 of the paper.

### Words

Put A=k−2=3n+d with 0 ≤ d ≤ 2 and n ≥ 6, and R=n+1. There are R disjoint pairs of active letters, n fixed letters F and d further fixed letters G, making exactly k letters. For t≥0 with u=t mod n, write the group

    X(t) F(u) Y(t) [G(u)].

The fourth position is present at u=1 if d≥1 and also u=4 if d=2. Each G is distinct. Thus every n groups have length A. The letters X,Y are the active pair t mod R, in one of two orders. The order is determined by the exclusive or of a bit b(t) and the parity of u plus the number of fourth positions in the row strictly before u. The extra positions are separated by at least three groups. In particular, if u≠n−1, the transition from t to t+R toggles the order at ordinary groups and preserves it at a four-letter group, provided b(t+R)=b(t).

### Constraints on the order bits

Require b(t+R)=b(t) unless t mod n=n−1. For each t and positive s, require a discrepancy at a group t+j and its translate t+j+nRs, where

    0 ≤ j < L = max(2s+1, ceil(Rs/4)).

This is the Clock interface. The phase z=floor((floor(t/n)+n−(t mod n))/R) is constant on the forced transitions and increases by s under that translate. A family of low-bit tests detects s not divisible by a chosen power of two T. At v=t mod R=0 the bit is a ternary signal of z which detects the remaining displacements. For n=6,...,12 the auxiliary tests are finite binary tables, verified separately by bit masks. For n≥13 the low tests read particular binary digits of z.

### Why the constraints suffice

An active letter cannot repeat in the same group. Equal active letters in distinct groups require a gap of at least R groups, hence distance at least A+1 even allowing for different offsets. A fixed letter repeats at distances divisible by A.

Any pair of adjacent active letters is a Y followed by an X, from successive groups. The pair cannot be reversed because the residues of the two groups increase by one modulo R. A direct repeat at distance below 2A must be R groups later, which would preserve both orientations. This is impossible. The first group is ordinary. If its row residue is n−1, the next residue is zero and its orientation must change.

For a reversed pair involving F or G at displacement below 5A plus a small endpoint correction, the two occurrences of the fixed letter have distance qA with 1≤q≤5. At F, equality of the active letters forces R to divide q. At G, the two neighbors belong to groups t and t+1, forcing q congruent to 1 or −1 modulo R. Only q=1 is possible and the required exchange is forbidden by the preserved orientation. A reversal of length at least six contains two active letters from consecutive groups in its first six positions. Their copies in reverse order would have group residues decreasing by one, impossible over this short distance. This excludes all reversals above threshold.

Every three consecutive letters contain a fixed letter and an active one. Thus a direct repeat of length at least three aligns modulo A, then modulo R in rows. Write its displacement as ARs. To exceed threshold it must contain more than Rs letters. But a run of Rs+1 letters sees active letters from at least L consecutive groups. Indeed in any three successive groups there are at most ten letters, and the distance from the first active position of group t to that of t+L is at most Rs+3. For L=2s+1 use at most s extra letters in 2s+1 groups. For L=ceil(Rs/4) use the maximum group size four. Starting immediately after the last active position of a group is the worst case. The required discrepancy in those active positions contradicts equality.

## A ternary supplement and a binary clock for all large rows

The two main statements are `URT.upgrade` in [Signal.lean](../lean/URT/Signal.lean) and `URT.wide` in [Wide.lean](../lean/URT/Wide.lean). They use the [Base](../lean/URT/Base.lean) and [Clock](../lean/URT/Clock.lean) interfaces unchanged. The proofs require only Std.

### 1. Coordinates and windows

Put $R=n+1$, $v(t)=t\bmod R$, and

$$z(t)=\left\lfloor\frac{\lfloor t/n\rfloor+n-(t\bmod n)}{R}\right\rfloor,\qquad
S(r)=\max\{2r+1,\lceil Rr/4\rceil\}.$$

Moving from $t$ to $t+R$ leaves $v$ unchanged. If $(t\bmod n)+1<n$, both $\lfloor t/n\rfloor$ and $t\bmod n$ increase by one. Hence $z$ is unchanged. Moving from $t$ to $t+nRr$ preserves both residues and increases the first quotient by $Rr$, so

$$v(t+nRr)=v(t),\qquad z(t+nRr)=z(t)+r.$$

These are `signalStep`, `signalResidue` and `signalCycle`. The phase numerator is nonnegative since $t\bmod n<n$.

### 2. Removing the divisibility exception

Let $T=2^m$ and suppose the supplied base already detects every positive displacement $r$ with $T\nmid r$ inside the window $0\le j<S(r)$, at a position with $v(t+j)\ne0$. At nonzero slots retain the base bit. At the zero slot use $f(z)$, where $f(0)=0$ and $f$ on positive arguments equals one exactly when the least significant nonzero ternary digit is two. Thus $f(3a)=f(a)$, $f(3a+1)=0$, and $f(3a+2)=1$. The step law holds by the coordinate calculation, and all base witnesses survive.

**Ternary window lemma.** For $s>0$, every interval of $3s$ consecutive nonnegative integers contains a $u$ with $f(u)\ne f(u+Ts)$.

If $3\nmid s$, the displacement is congruent to one or two modulo three. Among the first three arguments choose a residue that the displacement sends from one to two or from two to one. For $s=3b$, take the first multiple $3a$ in the interval, at most two places after its start. By induction there is $0\le i<3b$ distinguishing $a+i$ from $a+i+Tb$. The multiple $3(a+i)$ still lies in the interval because its offset is at most $2+3(3b-1)=3s-1$. Applying the triple identity proves the claim. See `signalWindow`.

**Sampling.** Either size hypothesis in `upgrade` suffices. From $3nR\le 2T$ we obtain $S(Ts)\ge 2Ts+1\ge 3snR$. From $12n\le T$ we obtain $S(Ts)\ge RTs/4\ge 3snR$. Take the first zero slot at $t+b$ with $b<R$. Select just the times

$$t+b+nRa,\qquad 0\le a<3s.$$

Each offset is strictly below $3snR$ because $b<R\le nR$. These samples all have slot zero. Their phases are precisely $z(t+b)+a$. The lemma detects the displacement $Ts$ on one of them. This uses the full-cycle identity directly and needs no interpolation or monotonicity argument between successive zero slots. See `signalSpan`, `signalAvoid` and `upgrade`.

### 3. Constructing the base for every n at least 13

Set $m=2\lfloor n/4\rfloor+2$. The stronger estimate $12(4k+3)\le 2^{2k+2}$ holds for $k\ge3$. It starts at $180\le256$, and each subsequent step adds 48 to the left and quadruples the right. Substituting $k=\lfloor n/4\rfloor$ gives $12n\le 2^m$.

At each nonzero slot $v$ read binary digit $h(v)$ of $z(t)$, numbering digits from zero. The digit at $v=0$ is immaterial. The implementation uses the following formula.

| $v\bmod4$ | $h(v)$ |
|---|---|
| 1 | 0 |
| 2 | 1 |
| 3 | $2+2\lfloor v/4\rfloor$ |
| 0 | $1+2\lfloor v/4\rfloor$ |

If $2^m\nmid r$, factor $r=2^a(2k+1)$ with $a<m$. The quotient $\lfloor(z+r)/2^a\rfloor$ exceeds $\lfloor z/2^a\rfloor$ by an odd integer. Thus digit $a$ flips for every starting phase. It remains to find this digit within every allowed window.

* For $a=0$, the slots $1,5,9,\ldots$ have internal gaps of four. The gap across the join is at most five. For $R=14,15,16$ this last gap is respectively two, three and four, so $\lceil R/4\rceil$ always suffices.
* For $a=1$, the slots $2,6,10,\ldots$ have gaps of at most six, and $S(r)\ge\lceil R/2\rceil\ge7$.
* For $2\le a<m$, choose $v=2a-1$ for even $a$ and $v=2a-2$ for odd $a$. These slots are in $1,\ldots,n$ and carry digit $a$. Since $r\ge4$, the window contains at least $R$ consecutive times.

The formal low-slot proof `wideLow` chooses the least $v\ge t\bmod R$ congruent to $d=1$ or $2$ modulo four, resetting to $d$ if $v>n$. The other cases are `wideHigh` and `wideRow`. If $n\equiv3\bmod4$, the last slot can read an additional digit $m$. This causes no issue because `Base` requires a witness for each nonmultiple of $2^m$ and imposes no period condition on its bit function. Applying `upgrade` gives `wide`.

## Small alphabets

### Statement and provenance

The source is J. D. Currie and L. Mol, [The undirected repetition threshold and undirected pattern avoidance, Theorem 5](https://arxiv.org/pdf/2006.07474#page=9). The construction and result are theirs. We give a formal proof using their substitutions, their marker from Lemma 4 and a short-range comparison of our own. In particular the induction below avoids any separate list of exceptional kernel repetitions.

The target is `URT.small_upper` in [URT/Small.lean](../lean/URT/Small.lean). The intermediary `URT.Small.Config.theoremFive` gives safety of the specified infinite word, including its initial $k-1$ symbols. Here safety means that if two blocks of length $r>0$ agree in the same order or in reverse order, and their starting positions differ by $p\ge r$, then $(k-2)r\le p$. This permits equality, exactly as required for avoidance of powers strictly above $(k-1)/(k-2)$.

The generator in [small.py](../scripts/certificates/small.py) uses the 36 binary images and the eight ternary images of the table on p. 9. The two default ternary images apply except at $k=5,6,8$. All 44 entries have been compared with the PDF text. The binary symbols $1,2$ are represented by false and true. For ternary symbols the two stored bits indicate, respectively, $2$ and $3$. The pair of zero bits thus means $1$.

### The infinite word

Write $L$ for the common length of the two images under $f$, and $d$ for the corresponding length under $g$. Define $v_0=1$ in the paper's alphabet. For $i>0$, read entry $i\bmod L$ of $f(v_{\lfloor i/L\rfloor})$, with all positions numbered from zero. This recursion is well founded since $L\ge2$. The certificate checks that $f(1)$ starts in $1$, so $v=f(v)=f^\omega(1)$. Let $t=g(v)$.

The labels are $0,\ldots,k-1$, with $0$ representing the paper's letter $k$. At time $i$, the state $S_i$ is a permutation listing letters by last use. Initially $S_0$ is the identity. The step selects slot $t_i-1$, moves that entry to the end and leaves the other entries in order. If $\sigma(t_i)$ acts on slots, then $S_{i+1}=S_i\circ\sigma(t_i)$. All slot and state permutations are proved bijective.

Write $Y_i=S_i(2)$. The output $W$ is a single initial letter $1$ followed by $Y$. The slots from $2$ onward move left, so

$$Y_{i+j}=S_i(2+j)\quad(0\le j<k-2),\qquad
  Y_{i+k-2}=S_i(t_i-1).$$

Consequently $W$ starts with $1,\ldots,k-1$ and $W_{k-1+i}$ is exactly the selected letter. These are `Config.head` and `Config.emit` in [Word.lean](../lean/URT/Small/Word.lean).

It suffices to prove safety of $Y$. Every prefix of $v$ occurs after a $1$. To see this, start with an occurrence of $11$ in $f(1)$ and apply $f$ twice at each extension. The last-letter map of $f$ is a permutation on two letters and its square is the identity. Each occurrence therefore remains preceded by $1$. As $g(1)$ ends in a digit other than $3$, the output position just before the copied prefix of $t$ is slot $1$ of the state at the start of that copy. The same permutation of labels then carries every subsequent letter of the prefix of $W$ into $Y$. This transfers both kinds of matches, including matches starting at position zero.

### Synchronization and return of the state

Both substitutions have the following checked property. In an arbitrary concatenation of two images, a window of one image length, starting inside the first image, determines its starting phase. A finite table maps a residue of the two packed window masks to this phase. Each of the four ordered pairs and each possible phase is checked directly. Equal windows thus have equal phases even if the table contains unused entries. The final symbols of the two images are distinct.

For either substitution of width $q$, equal factors of length $m\ge q$ have separation divisible by $q$. Looking at the last symbol of each covered block, starting with the block containing the first position, yields a match of length at least $\lfloor m/q\rfloor$ in the input. This includes the first, possibly partial, block. If two decoder states coincide at the first matched positions, they also coincide at the preceding block boundaries. Indeed the two equal first input symbols yield identical transitions from those boundaries to the starts, and their common permutation is cancellable.

For the binary word we compare states at times $di$. Write $K(i,P,H)$ when $S_{di}=S_{d(i+P)}$ and the binary factors of length $H$ at positions $i$ and $i+P$ coincide. The certificate verifies a single relabelling $\phi$ on all slots and both binary letters $a$ with

$$\sigma(g(a))\circ\phi=\phi\circ\sigma(g(f(a))).$$

Here $\sigma$ acts on a word by composing its successive slot steps. Induction over the binary positions gives $S_{di}\circ\phi=\phi\circ S_{dLi}$. Thus, for $H\ge L$, the phase check and cancellation give

$$L\mid P,\qquad K(\lfloor i/L\rfloor,P/L,\lfloor H/L\rfloor).$$

[Block.lean](../lean/URT/Small/Block.lean), [Fixed.lean](../lean/URT/Small/Fixed.lean) and [Drop.lean](../lean/URT/Small/Drop.lean) implement these steps.

For a direct match in $Y$ of length $r\ge k$, the equality $Y_i=Y_{i+k-2}$ detects exactly the digit $3$. The certificate excludes $33$. At one of the first two matched positions the digit therefore differs from $3$. After this step, slot $1$ is the letter just read. Together with the $k-2$ visible slots this identifies all but one entry of the state. The last entry is forced by bijectivity. From the equal states the decoder recovers equal digits for at least $r-k$ steps, using the displayed formula for $Y_{i+k-2}$. If $r-k\ge d$, synchronization for $g$ now gives $d\mid p$ and a relation $K(i',p/d,\lfloor(r-k)/d\rfloor)$ at some binary position $i'$.

### Direct matches of arbitrary length

Set $A=k-2$, $B=k+dL$, and $b=d+\lceil(k-1)/L\rceil$. The proof checks $d\le b\le k$ and $k+dL\le Lb+1$. We prove by induction on the positive period $P$ that

$$K(i,P,H),\quad H\ge1 \quad\Longrightarrow\quad A(dH+b)\le dP. \tag{1}$$

When $H\ge L$, apply the preceding descent and use the induction hypothesis. It suffices that $dH+b\le L(d\lfloor H/L\rfloor+b)$, which follows from $b\ge d$.

When $1\le H<L$, a violation of (1) would give a period $p=dP<AB$. Equal states and the $H$ matching binary symbols imply a direct match of length $dH+A$ in $Y$. Our finite checks exclude a direct match of length $1+C(p)$ at each $0<p<AB$, where $C(p)=\lfloor p/A\rfloor$ except that, for $d\mid p$ and $A<b$, we take the minimum of this cap and

$$d\left(\left\lfloor\frac{\max(p-Ab,0)}{dA}\right\rfloor+1\right)+A-1.$$

If $A\ge b$ then $p<A(dH+b)$ gives $1+C(p)\le dH+A$. If $A<b$ then $\max(p-Ab,0)<dAH$ and the same conclusion follows using the second cap. This proves (1). The extra cap is used only for $k=4,5,6$.

A direct violation with $r<B$ has $p<AB$ and is already excluded. For $r\ge B$, the first descent through $g$ gives binary length at least $L$. Descend once more through $f$ and apply (1) at length $H'=\lfloor(r-k)/(dL)\rfloor\ge1$. Since

$$r\le dLH'+k+dL-1\le L(dH'+b),$$

(1) gives $Ar\le p$ as required. See [Long.lean](../lean/URT/Small/Long.lean).

### Reverse matches

The certificate excludes every digit pattern $3\,?\,2$ and contains $1231$ in every window of $N$ digits. Here $N$ is the per-alphabet marker length in the table below. If digit $t_i$ differs from $3$, then $Y_i=Y_{i+k-1}$ exactly when $t_{i+1}=2$. At a marker starting at $i$ the output therefore satisfies

$$Y_i=Y_{i+k-1},\qquad Y_{i+2}=Y_{i+k}.$$

If the length-$k+2$ output factor were reversed at some position $x$, the second equality would imply $t_{x+1}=3$. The first would imply $t_{x+3}=2$, since $t_{x+2}$ cannot be $3$. This contradicts the excluded pattern. Any reverse match must consequently have $r<k+N$. See [Decode.lean](../lean/URT/Small/Decode.lean).

Suppose $Ar>p$ with $p\ge r$. Set $g_0=p-r$, the gap between the equal arms. Then $0\le g_0<(k-3)(k+N)$. Retaining only the innermost $q+1$ letters per arm, where $q=\lfloor g_0/(k-3)\rfloor$, preserves a reverse violation. For every such gap the finite checker starts with all admissible starts, then removes positions at which the two letters at offsets $q-j$ and $q+1+g_0+j$ differ, for $0\le j\le q$. It requires the remaining mask to be empty.

### Finite factors and exact checks

Each test needs at most $(k-1)B$ positions. For each alphabet choose a seed $s$ and a number $c$ of consecutive binary letters as in the table. The checker proves $dL^2+(k-1)B\le c\,dL^2$. It checks that $s$ contains all possible $c$-letter factors. At $k=6,8$ every adjacent pair is allowed. For the other cases the checker proves by induction that $22$ cannot occur, checking pairs across all allowed block boundaries. Thus any test interval in $t$ can be placed inside $g(f^2(s))$ at an offset below $(|s|-c+1)dL^2$. The seed need not itself occur in $v$.

| $k$ | $L$ | $d$ | $b$ | $N$ | $s$ | $c$ |
|---|---|---|---|---|---|---|
| 4 | 11 | 2 | 3 | 11 | 1121 | 2 |
| 5 | 9 | 4 | 5 | 19 | 1121 | 2 |
| 6 | 7 | 5 | 6 | 23 | 11221 | 2 |
| 7 | 15 | 2 | 3 | 13 | 1121 | 2 |
| 8 | 14 | 5 | 6 | 18 | 11221 | 2 |
| 9 | 17 | 2 | 3 | 11 | 1121 | 2 |
| 10 | 25 | 2 | 3 | 13 | 1121 | 2 |
| 11 | 19 | 2 | 3 | 13 | 1121 | 2 |
| 12 | 23 | 2 | 3 | 13 | 1121 | 2 |
| 13 | 16 | 2 | 3 | 11 | 2111212 | 3 |
| 14 | 21 | 2 | 3 | 13 | 1121 | 2 |
| 15 | 17 | 2 | 3 | 13 | 2111212 | 3 |
| 16 | 31 | 2 | 3 | 13 | 1121 | 2 |
| 17 | 19 | 2 | 3 | 13 | 2111212 | 3 |
| 18 | 21 | 2 | 3 | 13 | 2111212 | 3 |
| 19 | 21 | 2 | 3 | 13 | 2111212 | 3 |
| 20 | 30 | 2 | 3 | 13 | 1121 | 2 |
| 21 | 23 | 2 | 3 | 13 | 2111212 | 3 |

A bit of a natural number represents one sampled position. Here each letter colouring has two hidden bit streams for slots $0$ and $1$, plus the output stream for the remaining slots. [Paint.lean](../lean/URT/Small/Paint.lean) proves that the checked shift-register equations realize a colouring of the actual decoded letters at every sampled offset. Thus a bit mismatch guarantees different letters, even if colours are repeated. The colourings need not be trusted or assumed injective. [Sample.lean](../lean/URT/Small/Sample.lean), [Signals.lean](../lean/URT/Small/Signals.lean) and [Local.lean](../lean/URT/Small/Local.lean) transfer the finite tests to every starting position in the infinite word.

Each of the eighteen generated modules uses `decide +kernel` to establish its data checks. The proof of `URT.small_upper` uses only Lean Std and the supplied Lean modules. The [main note](main.md) gives commands for comparing the data sources.
