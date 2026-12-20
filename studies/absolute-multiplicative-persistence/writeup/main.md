# Extremal values of absolute multiplicative persistence

> Technical note for the Lean formalization. The main statement is [`Lamont.conjecture7`](../lean/Envelope.lean). This study has not undergone journal peer review.

**Result.** Maximizing digit-product persistence over integer bases produces a sharp quadratic law for bijective numeration. Level $a>0$ first appears at $a(a+1)$, with the unique maximizing base $a$. We characterize all high values in a growing window around this point. For $a\geq6$, exactly three integers before the next record attain the current record. A separate construction gives any prescribed height to every sufficiently large input in a single base that works simultaneously for ordinary and bijective digits. These results settle Conjectures 2, 7 and 8 of Lamont-Smith [1].

## 1. Two systems of digits

Fix a positive integer $n$. In bijective base $b\geq1$ the available digits are $1,\ldots,b$. Peeling off the low digit gives $n=qb+r$ with $1\leq r\leq b$. Equivalently $q=\lfloor(n-1)/b\rfloor$. Iterate on $q$ until zero. This works also for unary notation. Let $P_b(n)$ be the product of the digits, with the empty product equal to one. Write $H_b(n)$ for the number of iterations needed to reach a value at most $b$.

Ordinary bases $b\geq2$ use digits from zero through $b-1$. The stopping condition is now a value strictly less than $b$. Denote this height by $h_b(n)$. As in [1, pp. 5, 22], set

$$A(n)=\max_{b\geq1} H_b(n),\qquad C(n)=\max_{b\geq2} h_b(n).\qquad (1)$$

Bases above $n$ contribute zero. Each iteration keeps its base fixed. Only the final maximum ranges over bases.

**Theorem 1.** For $a\geq1$, the least positive argument with $A(n)=a$ is $a(a+1)$. Only base $a$ realizes this value there. The zero level consists of $1$.

**Theorem 2.** For each $a\geq0$ both level sets are finite. More precisely, with $q=a+1$,

$$A(n)=a\ \Rightarrow\ n\leq q((q+1)!-1),\qquad C(n)=a\ \Rightarrow\ n<(q+1)(q+1)!.\qquad (2)$$

The exact description near a record appears in Theorems 3 and 4. We make no claim about unboundedness in any one fixed base.

## 2. Cost of a product step

Suppress the base in $P$ and $H$. For $n>b$, one has $P(n)=rP(q)$ and $P(q)\leq q$. Indeed, the latter follows by induction, since

$$n-P(n)\geq q(b-r)+r\geq b.\qquad (3)$$

The induction starts at the positive one-digit numbers, where $P(n)=n$. Thus all trajectories terminate. With ordinary digits, a step from $n\geq b$ has product at most $q(b-1)<qb\leq n$, by the same induction on the positive prefix.

**Lemma 1.** For two bijective digits $1\leq q,r\leq b$,

$$H(qb+r)=1+H(qr)\leq\min(q,r).\qquad (4)$$

To bound by $q$, apply induction on the leading digit. The product is at most $qb$, so its new prefix is at most $q-1$. Prefix zero means that the trajectory has stopped. Interchanging $q,r$ leaves the first product unchanged and proves the other bound. In particular, for $1\leq j\leq b$,

$$H((j+1)b)=j,\qquad H(b^2+j)=j.\qquad (5)$$

The first trajectory runs down the multiples of $b$ to $b$. The second begins with the product $jb$ and then follows the same rule.

**Lemma 2.** Put $y=P(n)$ and $D=n-y$. For $n>b$ we have $y\leq bD$. For $n>b(b+1)$ we also have

$$D\geq b(b+1),\qquad y^2\leq D^3.\qquad (6)$$

To prove the first assertion use induction to show $(b+1)y\leq bn$. For two digits this reduces to $bqr+qr\leq b^2q+br$. For a longer expansion, $(b+1)P(q)\leq bq$ by induction, and multiplication by $r\leq b$ completes the step.

When $q>b$, (3) gives $P(q)\leq q-b$. Consequently

$$D\geq q(b-r)+(b+1)r\geq b(b+1).$$

This and $y\leq bD$ give the cubic bound. The large initial loss in a long expansion is what isolates the short words close to a record.

## 3. The first argument of each level

**Proof of Theorem 1.** We prove by strong induction on $n$ that

$$H_b(n)(H_b(n)+1)\leq n.\qquad (7)$$

The one-digit case is immediate. In unary, every longer word has height one. For two digits let $a=H_b(n)$. By (4), $q,r\geq a$ and $b\geq a$, giving $n\geq a^2+a$.

For at least three digits take $b\geq2$ and $m=H_b(y)$. Induction gives $m(m+1)\leq y$. We need $D\geq2(m+1)$. If $m\geq2b$, use $bD\geq y$. If $m<2b$ and $b\geq3$, use $D\geq b(b+1)\geq4b$.

This leaves $b=2$ with $m<4$. The bound $D\geq6$ works for $m\leq2$. For $m=3$, if $q\leq6$ then $y\leq2(q-2)\leq8$, contradicting $y\geq12$. Otherwise (6) applied to $q$ gives $P(q)\leq q-6$, hence $D\geq14$. This finishes the induction.

At $n=a(a+1)$, (5) gives height $a$ in base $a$. Inequality (7) forbids any larger value there or any earlier occurrence. This proves the positive-level and unboundedness assertions in [1, Conjecture 7]. For zero, unary gives positive height to all $n>1$.

**Uniqueness.** Equality in the two-digit argument requires $q=r=b=a$. Unary equality requires $a=1$. If a longer word in base $b\geq2$ gave equality, then $b<a$, $y\geq a(a-1)$ and $D\leq2a$. Therefore

$$b(b+1)\leq2a,\qquad a\leq2b+1,\qquad b\leq3.$$

Only $(b,a)=(2,3),(2,4),(2,5),(3,6),(3,7)$ need checking. Direct digit multiplication gives $y=4,4,16,3,12$, respectively, all below $a(a-1)$.

**A table entry.** Table 39 of [1, p. 24] prints 1471 in row 10. Formula (12) there is correct for positive levels. Its row 10 should read 110, also checked in `Lamont.table39`. The table lists 1 separately at level zero.

## 4. A common base at every large argument

**Lemma 3.** Write $n=(q+1)b-d$ with $0\leq q\leq b$ and $0\leq d<b$. Then

$$H_b(n)=q\quad\Longleftrightarrow\quad q!\,d<b.\qquad (8)$$

For $q=0$ the assertion holds since $n$ is one digit. Otherwise the initial digits are $q,b-d$, and the next value is $qb-qd$. If $qd\geq b$ this value is at most $(q-1)b$ and its height is below $q-1$ by (4). Here $q=1$ is impossible. If $qd<b$, induction with $q-1$ and deficit $qd$ proves (8). With ordinary digits the same induction gives the sufficient condition $q!d<b$ when $q<b$ and $d>0$. Each intermediate low digit then lies strictly between zero and $b$.

**Proof of Theorem 2.** Fix $q\geq1$. For bijective digits choose $b=\lceil n/(q+1)\rceil$ and $d=(q+1)b-n$, so $0\leq d\leq q$. Suppose that

$$n>q((q+1)!-1).\qquad (9)$$

Then $b\geq q\,q!$, because $b\leq q\,q!-1$ would give $n\leq(q+1)(q\,q!-1)$. In particular $q\leq b$. We have $q!d<b$ unless both $d=q$ and $b=q\,q!$. That boundary case contradicts (9). Thus (8) gives height exactly $q$.

For a single base working in both systems, suppose $n\geq(q+1)(q+1)!$. Choose instead

$$b=\lfloor n/(q+1)\rfloor+1,\qquad d=(q+1)b-n.\qquad (10)$$

Now $1\leq d\leq q+1$ and $b>(q+1)!$. Hence $q<b$ and $q!d<b$, and both heights equal $q$. This construction includes $q=0$. It supplies the bounds (2) upon taking $q=a+1$. The lower endpoint of either level is bounded by positivity of the input. This proves [1, Conjectures 2 and 8].

For example, $q=4$ and $n=603$ give $b=121$ and $d=2$. Both digit conventions yield the trajectory $603,476,339,194,73$. The result concerns a prescribed height in one base, so it gives a lower bound for the maximum over all bases.

## 5. Rigidity over a growing window

For positive $a,b$ define a condition $E(a,b,n)$ by the following alternatives,

$$n=(u+1)b,\quad a\leq u\leq b,\qquad\mathrm{or}\qquad n=b^2+v,\quad a\leq v\leq b.\qquad (11)$$

**Theorem 3.** For integers $w\geq0$ and $a\geq4(w+1)^3$, throughout $1\leq n\leq a(a+w)$ one has

$$H_b(n)\geq a\quad\Longleftrightarrow\quad E(a,b,n).\qquad (12)$$

Consequently $A(n)\geq a$ there exactly when some $b$ satisfies (11). The window can grow with $a$. The test needs only two elementary factorizations and the indicated range restrictions.

**Proof.** Formula (5) gives sufficiency. Suppose $H_b(n)\geq a$. For the first product $y$ we have $y\geq a(a-1)$ by (7), so $D\leq a(w+1)$. Three or more digits would imply by (6) that

$$a^2(a-1)^2\leq y^2\leq D^3\leq a^3(w+1)^3.$$

This would force $(a-1)^2\leq a^2/4$, impossible for $a\geq4$. Thus $n=qb+r$ with both digits at least $a$ by (4). It follows that $b\leq a+w$.

The key point for two digits is a second application of (4). Write $h=b-q$ and $d=b-r$. If both deficits are positive, then $hd\leq w^2<a-1$. In particular $d<q$ and $hd<b$. The product has the expansion

$$y=(b-h)(b-d)=(q-d)b+hd.\qquad (13)$$

Its low digit bounds $H_b(y)$ by $hd<a-1$, a contradiction. Hence one initial digit equals $b$, which gives precisely (11).

**A sharper range.** The last argument only used $w^2+1<a$ once the two-digit representation and the upper bound for $b$ were available. We now obtain these facts directly between successive records. This lowers the starting level to 6 and gives the exact count.

## 6. Between two consecutive records

**Theorem 4.** For $a\geq6$ and $1\leq n<(a+1)(a+2)$, equivalence (12) holds. In particular

$$A(n)=a\quad\Longleftrightarrow\quad n\in\{a(a+1),(a+1)^2,(a+1)(a+2)-1\}.\qquad (14)$$

**Proof.** Assume $H_b(n)\geq a$. Again $y\geq a(a-1)$, so $D\leq4a+1$. As $y\leq bD$ this gives $a\leq4b+1$. Unary is impossible. For $2\leq b\leq5$, necessarily $42\leq n\leq505$. A finite check gives $(H_b(n)+1)(H_b(n)+2)\leq n$ on this rectangle, contradicting our assumptions. To reproduce it, for each $b$ fill a row indexed by $j=1,\ldots,505$ with zero for $j\leq b$ and otherwise one plus the entry at $P_b(j)$. Test the inequality from column 42 on. Lean checks this finite assertion by kernel reduction in `small_bases`.

For $b\geq6$, suppose $n>b(b+1)$. Then $b(b+1)\leq D\leq4a+1$, so $a>b$. Put $t=a-b$, with $1\leq t\leq3b+1$. The first $t$ steps each cost at least $b(b+1)$ by (6) and (7). The remaining value is at least $b(b+1)$. Thus $n\geq(t+1)b(b+1)$, exceeding our upper bound $a^2+3a+1$. Indeed the difference is $t(b^2-b-t-3)-2b-1$. This is positive for $t=1$. For $t\geq2$, the factor in parentheses is at least $b+1$.

Hence there are two digits $q,r\geq a$, so $n\geq a(b+1)$ forces $b\leq a+2$. Apply (13) with $w=2$. In (11) the strict upper bound now allows only $b=a$ or $a+1$ and $u=a$ or $v=a$. This proves (14) using (7). Level 5 has the additional point $39$, of height 5 in base 3.

**Verification.** The main declarations are `Lamont.conjecture7`, `conjecture8`, `conjecture2`, `window` and `three_points`, all in the same namespace.

### Reference

[1] T. Lamont-Smith, [Multiplicative Persistence and Absolute Multiplicative Persistence](https://cs.uwaterloo.ca/journals/JIS/VOL24/Lamont/lamont5.pdf), Journal of Integer Sequences 24 (2021), Article 21.6.7, pp. 5, 16–17, 22, 24.
