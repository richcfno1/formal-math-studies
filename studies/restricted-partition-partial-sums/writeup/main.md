# Partial sums and the support of restricted partition polynomials

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Dilcher and Ericksen proposed testing partial sums to decide whether a specified product occurs in a restricted partition expansion. At the level of indexed terms the test works in every base above two and fails in base two. We determine the exact threshold for a prime-modulus extension and the minimum number of prefix sums needed. After collection of equal monomials, the original test requires an additional restriction on the exponent parameters. Lean verifies the criteria directly from multinomial coefficients.

## 1   The two meanings of inclusion

Write $M_b$ for the integers whose base-$b$ digits are zero or one. For $k=\sum_j c_j b^j$ in this set put $d_t^b(k)=\sum_j c_j t^j$. The exponent base $t$ may equal one. Fix a strictly increasing list of positive weights $v_i$, positive integers $t_i$, and a target $n$. In (66) of [1] an index is a tuple in $M_b^\lambda$ with $\sum_i v_i k_i=n$. Its product and multiplier are

$$Z(K)=\prod_i z_i^{d_{t_i}^b(k_i)},\qquad A(K)=\binom{\sum_i h_i}{h_1,\ldots,h_\lambda}\bmod 2,$$

where $h_i=d_2^b(k_i)$. The remark preceding Example 24 proposes the test

$$\sum_{i\in I} k_i\in M_b\quad\text{for every set of indices } I.\qquad (1)$$

An indexed term survives when $A(K)=1$. Its product occurs in the collected polynomial when some surviving index has that product. Both readings matter when distinct indices have equal exponents.

## 2   Three sharp criteria

**Theorem 1.** For $\lambda\geq2$, test (1) characterizes survival for all input data exactly when $b\geq3$. For a single entry it always works. For fixed positive exponent parameters and $\lambda\geq2$, it characterizes occurrence after collection for all weights and targets exactly when $b\geq3$ and at most one parameter is one.

Consider $b=2$, weights $1,2$, target three and tuple $(1,1)$. All partial sums lie in $M_2$, yet the multiplier is $2\bmod 2=0$. Both exponents equal one. Any other tuple with these exponents would have both coordinates positive, and the target forces them both to be one. Collection cannot restore this product.

**Theorem 2.** Let $p$ be prime and $b\geq p$. Permit all digits from zero through $p-1$, recode in base $p$ and test the multinomial coefficient for nonvanishing modulo $p$. The analogous partial-sum test is valid for all tuple lengths precisely when $b\geq2p-1$. In this range it suffices to test subsets of size at most $p$. No smaller uniform bound works.

**Theorem 3.** With the hypotheses of Theorem 2 put

$$d=\left\lfloor \frac{b-1}{p-1}\right\rfloor-1.$$

On tuples of length $N$, a fixed selection of at most $m$ prefix tests detects survival for every input exactly when $N\leq1+dm$. This is an existence criterion for a selection, independent of the tuple. For $p=2$ and $b\geq3$ the minimum for $N\geq1$ is $\lceil(N-1)/(b-2)\rceil$.

## 3   Multinomial divisibility from the digits

Denote the new digit set of integers by $M_{b,p}$ and let $c_{ij}$ be digit $j$ of $k_i$, starting with digit zero. Set $h_i=\sum_j c_{ij}p^j$. The following criterion is the classical carry criterion of Dickson [2], also quoted in [1]. We give the valuation calculation used in our formalization.

$$p\nmid\binom{\sum_i h_i}{h_1,\ldots,h_N}\quad\Longleftrightarrow\quad \sum_i c_{ij}<p\ \text{ for every }j.\qquad (2)$$

Let $F(u)$ be the multiplicity of $p$ in $u!$, and $D(H)$ its multiplicity in the multinomial for a tuple $H$. Write $h_i=c_i+p f_i$, where $0\leq c_i<p$. Put $u=\sum_i f_i$ and $r=\lfloor(\sum_i c_i)/p\rfloor$. Counting multiples of $p$ gives $F(pv+c)=v+F(v)$ for $0\leq c<p$. Subtract the factorial orders in the denominator from that of the numerator. The result is

$$D(H)=D(f)+r+F(u+r)-F(u).\qquad (3)$$

The last difference is nonnegative. Thus the valuation vanishes precisely when $r=0$ and the valuation of the shorter expansion vanishes. Passing from $K$ to the coordinatewise quotients by $b$ effects exactly this deletion of the units digits. The sum of the original entries decreases strictly until all are zero. Iterating proves (2), including zero entries and the empty tuple.

Call a tuple clear when the column sums in (2) are below $p$. Every subtuple of a clear tuple is clear. Since $p\leq b$, the actual sum has these column sums as digits and belongs to $M_{b,p}$.

## 4   Recovering column sums from partial sums

Suppose $b\geq2p-1$. Start with the empty tuple and insert an entry at a time. If the old tuple is clear, adding an admissible entry gives column sums at most $2p-2<b$. Thus there is no carry in the original base, even if a column reaches $p$. Membership of the new sum in $M_{b,p}$ forces every column below $p$ again. This proves sufficiency in Theorem 2. It uses only the successive prefixes.

Suppose instead $p\leq b<2p-1$. Both entries in

$$K=(p-1,\ b+1-p)$$

are positive and less than $p$. Their sum is $b$, written as $10$ in base $b$. All subtuple sums pass. The units column totals $b\geq p$, so (2) fails. In particular no selection of sums can repair the test in this range if acceptance requires only that the selected sums pass.

**Size of the tested subsets.** Assume the threshold holds and test every subset of size at most $p$. By the result just proved, each such subtuple is clear. If a column has at least $p$ positive digits, the subtuple of any $p$ of them already violates clarity. Otherwise all its positive digits occur in a subtuple of size below $p$. Its sum is again below $p$. Conversely, $p$ copies of one pass all tests of size below $p$ and fail (2).

At $p=2$ this gives the indexed assertion of Theorem 1. The individual entries are already admissible. Testing pairs of positions therefore suffices, even if their values coincide. In Example 24 of [1] the two entries equal to one are indeed tested together.

## 5   Which prefixes must be checked?

Include position one as a free test. For $N\geq2$ the exact rule for a successful schedule is that position $N$ be tested and no gap between consecutive tested positions exceed $d$. We ignore repeats and positions beyond $N$.

For sufficiency, suppose a checked prefix of length $i$ is clear. In the next $g\leq d$ positions the column sums can rise to at most

$$(g+1)(p-1)\leq(d+1)(p-1)<b.$$

Hence the next tested prefix reveals the actual column sums. Induction proves that the whole tuple is clear whenever all selected sums pass.

If position $N$ is omitted, put one in the first position and $p-1$ in the last, with zeros elsewhere. All tests pass but the units sum is $p$. Now suppose two successive checked positions are separated by more than $d$, the second being $j$. Define

$$r=b-(d+1)(p-1),\qquad 1\leq r\leq p-1.$$

Put $r$ in position one and $p-1$ in each of the final $d+1$ positions of the prefix ending at $j$. Fill the remaining positions with zeros. Earlier checks see $r$ and checks from $j$ onward see $b$. Both values are admissible, although (2) fails.

A schedule of $m$ checks can therefore reach at most $1+dm$. Conversely, for $d>0$ take steps of size $d$ from one, shortening the last step as necessary. When $d=0$ no schedule works past one. This proves Theorem 3. For example, with ten entries and $p=2,b=5$ one can test precisely the prefixes of lengths four, seven and ten.

## 6   Equal products from distinct indices

When $t_i\geq2$, the exponent $d_{t_i}^b(k_i)$ determines $k_i$. Its expansion in base $t_i$ uses only zeros and ones, which can be read back in base $b$. If there is just one exceptional coordinate, the weighted sum and its positive weight recover the missing coordinate as well. Thus an exponent vector determines the tuple whenever at most one parameter equals one.

Now take two positions $i<j$ with $t_i=t_j=1$. Choose strictly increasing weights with $v_j=bv_i$. To see that enough room is available, number positions from zero, put $c=\lambda+1$, and use

$$v_k=c+k\ (k<j),\qquad v_k=b(c+i)+k-j\ (k\geq j).$$

At the two selected positions put the following pairs, setting all other coordinates to zero.

$$K=(b,b),\qquad L=(b^2,1).$$

The targets agree since $bv_i+bv_j=b^2v_i+v_j$. Both products equal $z_i z_j$. In $K$ the two ones occupy the same column and its multiplier vanishes. In $L$ the two columns are distinct, so its multiplier is one. The coefficient in (66) is a sum of nonnegative residues, and the product survives collection.

This proves exactly when the indexed decision can be read off from the collected coefficient, uniformly over weights and targets. Combining it with Section 4 and the binary obstruction proves the remaining claim of Theorem 1. For particular fixed weights the equal-product example need not be available. The theorem makes no claim that every choice of weights fails.

## 7   Formal scope and independent checks

The Lean definition `read` evaluates the finite digit list at the new base, even at base one. The proof `criterion` starts with the natural-number multinomial. Theorems `threshold`, `small_iff` and `sharp_size` prove Theorem 2. The exact spacing rule is `schedule_iff` and the sharp budget is `optimal`. Prefix lengths in the formal criterion include the free first position. Empty and out-of-range tests have no effect.

The coefficient in `Fiber` sums over the box of entries from zero to $n$, imposing the weighted equation and the exponent vector. Positivity of the weights bounds each admissible entry by $n$. The equivalence `collected` therefore covers every summand of (66). Theorems `indexed_iff` and `support_iff` give the two assertions for at least two positions. The proof takes the right side of (66) as the object in the question. No generating-function identity is needed.

An independent factorial calculation checked 146,112 three-entry tuples of at most two digits over the tested bases for primes two, three and five. All 5,588 prefix schedules through length seven in those bases were compared with all single-column inputs. The enumeration also recovered exactly four surviving tuples among the 25 in Example 23 of [1].

Searches by title, authors and the partial-sum condition found no earlier explicit resolution of the remark. This does not establish priority. The carry criterion itself is classical.

### References

[1] K. Dilcher and L. Ericksen. [Polynomial Analogues of Restricted b-ary Partition Functions](https://cs.uwaterloo.ca/journals/JIS/VOL22/Dilcher/dilcher44.pdf#page=20). Journal of Integer Sequences 22 (2019), Article 19.3.2, pp. 17–20.

[2] L. E. Dickson. Theorems on the residues of multinomial coefficients with respect to a prime modulus. Quart. J. Pure Appl. Math. 33 (1902), 378–384.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
