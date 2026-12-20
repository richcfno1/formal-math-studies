# When a projection suffices for increasing tests

All families below are finite. Write $D$ for an output family and $F$ for an input family on the same finite ground set. Two conditions involving $A$ suffice.

1. For all $z\in D,x\in F$ we have $z\cap x\in D$.
2. Whenever $z\in D,x\in F$ and $z\cap A\subseteq x\cap A$, we have $z\cup x\in F$.

The second condition says exactly that $A$ hits each $z\setminus x$ arising from a missing union. A choice independent of $D$ is to keep all coordinates that cannot be added freely to every row in $F$. Indeed, for comparable traces each element of $z\setminus x$ can then be added to $x$ successively. Sometimes the partner allows a smaller choice. For $F=D=\{\varnothing,ab\}$, one may take $A=\varnothing$ although neither individual point can be added freely.

## Which differences must be tested

There is a stronger statement. Fix any label function $L$ on output rows. On a pair with $z\cap A\subseteq x\cap A$ require both $z\cup x\in F$ and $L(z\cap x)=L(z)$. The constant label recovers condition 2. It is enough to verify these requirements when all points of $z\setminus x$ have identical incidence columns in $F$.

Induct on the difference under strict inclusion. If some $t\in F$ contains a point $i$ of the difference and omits another point $j$ of it, apply the result first to $(z\cap t,x)$. This gives $w=(z\cap t)\cup x\in F$. Now use $(z,w)$ and $(z\cap w,x)$. Their differences omit $i$ and $j$ respectively. All three comparisons have comparable traces, and condition 1 guarantees the required output memberships. We get

$
 z\cup x=z\cup w\in F,\qquad
 L(z)=L(z\cap w)=L(z\cap w\cap x)=L(z\cap x).
$

If the columns are pairwise distinct, a difference contained in one such class has at most one point. Empty differences need no test. For a constant label this proves that $A$ works exactly when it contains every singleton witness for a missing union. The least such set is unique. This minimality concerns the hitting condition, which is a sufficient condition for the probabilistic result below.

## The comparison

Let $p$ have constant nonnegative mass $c$ on $F$ and vanish outside it. Let $r$ be nonnegative, vanish outside $D$ and satisfy $r(w)\ge r(z)$ for $w\subseteq z$ in $D$. We compare measures by all nonnegative increasing tests. For probability measures this agrees with testing all increasing real functions since one can subtract their minimum.

For traces $a\subseteq b$ on $A$, write $r_a,p_b$ for the **unnormalized** restrictions to the corresponding fibers. For all $z,x$,

$$
r_a(z)p_b(x)\ \le\ r_a(z\cap x)p_b(z\cup x).
$$

When the left side is positive the meet has trace $a$ and lies in $D$, and the join has trace $b$ and lies in $F$. The input mass is unchanged while the output mass can only increase. For a nonnegative increasing test $f$ apply [the four functions theorem](https://doi.org/10.1007/BF00536201) to $r_a f,p_b,r_a,p_b f$. This gives

$$
\left(\sum_z r_a(z) f(z)\right)\left(\sum_x p_b(x)\right)
\le
\left(\sum_z r_a(z)\right)\left(\sum_x p_b(x) f(x)\right).
$$

Using the four functions theorem permits zeros throughout. Define $m(a)$ as the $r_a$-mean of $f$, setting it to zero if the mass vanishes. Let $g(b)=\max_{a\subseteq b}m(a)$. This function is nonnegative and increasing. For each $b$ with positive input mass it is at most the $p_b$-mean of $f$. Therefore

$$
\sum_z r(z) f(z)
\le\sum_z r(z) g(z\cap A)
\le\sum_x p(x) g(x\cap A)
\le\sum_x p(x) f(x).
$$

Only the middle comparison uses projected domination. Conversely each projected test is an increasing test on the whole ground set. The envelope argument works on any finite partially ordered label set.

## Entropy optimization

For intersection-closed $F,G$, their cross intersection family $D$ satisfies condition 1 for both inputs. For instance $(x\cap y)\cap x'=(x\cap x')\cap y$. Give the inputs constant weights on their own rows, usually $1/|F|$ and $1/|G|$. Use separate hitting sets $A,B$ for condition 2.

Optimize Shannon entropy among probability laws on $D$ subject only to the two projected comparisons. The feasible set is compact. It lies in the unit box and is an intersection of closed half spaces with the probability simplex and the support constraints. Given one feasible law, entropy attains a maximum by continuity, including at zero mass.

If an optimizer has $r(z)>r(w)$ for $w\subseteq z$ in $D$, average the two masses. This does not increase any increasing test. Strict concavity of $-t\log t$ on the nonnegative reals makes the entropy strictly larger, a contradiction. The optimizer thus satisfies the hypothesis of the comparison and passes both full tests. Every full competitor passes the projected tests. This proves both optimality and replacement, even for a starting law whose masses are not decreasing.

The Lean statements allow empty families. The comparison of nonnegative measures still makes sense. The replacement result requires a projected feasible probability law as a hypothesis.

## Examples and boundaries

In the three-point example in the README, the only coordinate of the first family that cannot be freely added is $a$. In the second family it is $b$. Both singleton hitting sets are checked in Lean, as is the failure of the empty choice in this example.

Two small examples explain the limits. They follow by inspection and are outside the formal statements.

* With $F=D=\{\varnothing,a\}$, the empty projection is admissible. A point mass on $a$ passes the projected test but fails full domination by the uniform law. This illustrates why replacement is useful.
* With $F=\{\varnothing,a,ab\}$ and $G=\{b\}$, uniform mass on $D=\{\varnothing,b\}$ is antitone. The empty projection loses the inequality on $b$, whose probabilities are $1/2$ and $1/3$. The missing union of $b$ with the empty input requires $b$ in the hitting set.

The theorem preserves the optimization under stochastic domination. It does not imply an entropy bound for every pair of families or require that the maximizing law be the intersection of a coupling with both original marginals exact.
