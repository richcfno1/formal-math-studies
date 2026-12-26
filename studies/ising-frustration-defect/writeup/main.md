# Detecting frustration from correlation deficits

## 1. Finite model and problem

For a finite group $G$ written additively, define a sign character by
$c(x+y)=c(x)c(y)$ and $c(x)^2=1$ with real values. Let $S$ be a finite index set carrying characters $c_i$ and put

$$
 W_v(x)=\prod_{i\in S}(1+v_i c_i(x)),\quad
 Z(v)=\mathbb E_x W_v(x),\quad
 N_a(v)=\mathbb E_x a(x) W_v(x),\quad
 R_a(v)=N_a(v)/Z(v).
$$

The expectation is uniform. A probe $a$ is any sign character. We compare $t$ and $u$ with $|u_i|\le t_i<1$. Each local weight is strictly positive. In the Ising case, $G$ is a binary cube, a coordinate is the sign $(-1)^{x_j}$, and $c_i$ is the product over the spins in an interaction. Removing the constant hyperbolic cosine factors gives $v_i=\tanh J_i$ in the usual dimensionless Gibbs law. The Lean definitions start at the product weights.

Signed connectivity in [Newman (1994), §1, p. 249, (1.8)](https://math.nyu.edu/~newman/disordered_ising_systems.pdf) reads $E_s(S_uS_v)=E_n(\eta_{u,v})$ for the pair model. The sign observable vanishes on disconnection and otherwise uses the sign product along an occupied path. This suggests an inverse question. **Which small pieces of the interaction system control the size of the comparison deficit, and how accurately can all coupling signs be explained by a single spin change?** We ask this for finite models and individual coupling choices.

[Ginibre’s general correlation framework (1970)](https://doi.org/10.1007/BF01646537) motivates the positivity argument. See also [Horiguchi and Morita (1979)](https://doi.org/10.1016/0375-9601(79)90814-4) on random interactions and [De Santis (2001)](https://doi.org/10.1214/EJP.v6-79) on strict phase-transition comparisons. Classical comparison, high-temperature expansion and gauge covariance are background. The problem treated here concerns a sum over minimal representations, finite stability, its inverse and extremal order. The search in [metadata](../metadata.json) did not establish priority.

## 2. A positive two-sided estimate

Write $c_B=\prod_{i\in B}c_i$, $v_B=\prod_{i\in B}v_i$. A representation of $a$ has $c_B=a$ identically. Let $\mathcal A(a)$ denote its inclusion-minimal representations in $S$. A neutral set has $c_C=1$. Define, for $|e|\le1$,

$$
 M=\sum_{D\in\mathcal A(a)}(t_D-eu_D),\qquad
 L=\prod_i(1-t_i^2),\quad H=\prod_i(1+t_i^2),\quad
 P=\sum_{C:\ c_C=1}2^{|C|}t_C.
$$

Every summand of $M$ is nonnegative. The main comparison (`gap_sandwich`) is

$$
 LM\le Z(t)Z(u)\,[R_a(t)-eR_a(u)]\le HPM. \tag{1}
$$

The neutral series $P$ includes the empty set. The leading constant on each side approaches one as all couplings vanish. No sign or nonvanishing hypothesis on $u$ is used. A missing representation gives a zero sum. For the constant probe the unique minimal representation is empty.

### Duplicate and regroup

A nontrivial sign character has mean zero by translation. Expanding a finite product and averaging therefore gives

$$
 \mathbb E_x\, a(x)\prod_i [r_i c_i(x)+s_i]
   =\sum_{B:\ c_B=a} r_B s_{S\setminus B}.
$$

Use independent configurations $x,x+y$ in the cross product $N_a(t)Z(u)-eZ(t)N_a(u)$. The replica factor at $i$ is

$$
 (1+t_i c_i(x))(1+u_i c_i(x+y))
 = A_i(y)c_i(x)+F_i(y),\qquad
 A_i=t_i+u_i c_i(y),\quad F_i=1+t_i u_i c_i(y).
$$

Thus the exact cross product is the sum over all representations $B$ of

$$
 T_B=\mathbb E_y\,(1-ea(y))A_B(y)F_{S\setminus B}(y). \tag{2}
$$

All factors are nonnegative. We have $A_i\le 2t_i$ and $1-t_i^2\le F_i\le1+t_i^2$.

For a minimal $D$, no nonempty neutral subset can occur in $D$ since deleting it would produce a smaller representation. The only representation of $a$ inside $D$ is $D$ itself. Applying the expansion twice gives

$$
 \mathbb E_y(1-ea(y))A_D(y)=t_D-eu_D.
$$

Keeping just those terms in (2) proves the lower bound. For every $B$ choose one minimal $D\subseteq B$. Then $C=B\setminus D$ is neutral and the map $B\mapsto(D,C)$ is injective because union recovers $B$. Bound $A_C\le 2^{|C|}t_C$ and $F_{S\setminus B}\le H$. Summing over the entire product of the two indexing families proves the upper bound. Counting all decompositions as an identity would be incorrect.

### Consequences for equality and small couplings

Equation (1) implies $|R_a(u)|\le R_a(t)$. Equality holds precisely when some single $e\in\{1,-1\}$ makes $t_D=eu_D$ for **every** minimal representation of that probe. For example, an unrelated frustrated factor can create wrong-sign nonminimal representations while leaving a given normalized correlation unchanged.

The factors $L,H,P,Z(t),Z(u)$ all tend to one. The theorem `transfer` takes any nonnegative scaling function and transfers a limit of the scaled $M$ to the equally scaled gap. For a conventional relative asymptotic one takes a strictly positive scale. The formal statement also allows zeros using Lean's total division. If the characters are nonconstant, every nonempty neutral set has at least two elements, so for a fixed system the two relative multipliers differ from one by $O(\max_i t_i^2)$ by the finite product expansions.

More specifically, let $d_i$ be positive integers and replace $t_i,u_i$ by $t_i x^{d_i},u_i x^{d_i}$. Here the coefficients can exceed one in magnitude as long as $|u_i|\le t_i$. Put $d(D)=\sum_{i\in D}d_i$. If $t_D-eu_D=0$ for all minimal representations with $d(D)<m$, then `leading_defect` proves

$$
 \lim_{x\downarrow0}\frac{R_a(t(x))-eR_a(u(x))}{x^m}
   =\sum_{D\in\mathcal A(a),\ d(D)=m}(t_D-eu_D).
$$

At the first nonzero weight there can be no further cancellation.

## 3. Quantitative inverse theorem

Suppose all interaction characters are nonconstant. Take an integer $r\ge1$ bounding the size of every minimal representation of each $c_i$. For $N=|S|$, $r=\max(1,N-1)$ always works. A minimal representation containing $i$ must be the singleton, and one omitting $i$ lies inside $S\setminus\{i\}$.

Let $K=L/(Z(t)Z(u))>0$. The theorem `inverse_bound` says that if $0\le b<1$ and

$$
 R_{c_i}(t)-|R_{c_i}(u)|\le K b^r\quad(i\in S),
$$

then some $y\in G$ satisfies simultaneously

$$
 |t_i c_i(y)-u_i|\le 2b,\qquad
 t_i>b\ \Longrightarrow\ |t_i c_i(y)-u_i|\le b^r.
$$

Choose $s_i$ as a sign of $R_{c_i}(u)$, choosing $+1$ at zero. By (1), each individual shortfall for a minimal representation of $c_i$ is at most $b^r$. The singleton is minimal by visibility, so $t_i-s_i u_i\le b^r$. On $T=\{i:t_i>b\}$ this implies $s_i u_i>0$. If $D\subseteq T$ minimally represents $c_i$ for $i\in T$, the strict threshold gives $t_D>b^r$. Consequently $s_i u_D>0$ and $\prod_{j\in D}s_j=s_i$.

Now take a nonempty neutral $B\subseteq T$ and $i\in B$. The set $B\setminus\{i\}$ represents $c_i$, so it contains a minimal such $D$. Removing $\{i\}\cup D$ leaves a strictly smaller neutral set, and the removed signs multiply to one. Induction shows that every neutral subset of $T$ has sign product one. This is sufficient for simultaneous realization, since

$$
 \mathbb E_y \prod_{i\in T}(1+s_i c_i(y))
 =\sum_{C\subseteq T:\ c_C=1} s_C \ge 1.
$$

Some $y$ makes every factor nonzero and therefore $c_i(y)=s_i$ on $T$. The singleton estimate now applies there. Outside $T$, $|u_i|\le t_i\le b$ suffices. This step avoids dividing by possibly zero couplings.

At $b=0$ we recover the exact global characterization (`global_rigidity`). Conversely, if $u_i=t_i c_i(y)$ for all $i$, a change of variables shows $R_a(u)=a(y)R_a(t)$ for every probe. Omitting visibility would invalidate amplitude recovery, since a constant factor cancels in every normalized moment.

## 4. The sharp family

In a circuit the only neutral subsets are empty and full, with $N\ge2$. For any such size, take $N-1$ coordinate characters and their product as the final character. The implementation `star` permits an unused coordinate. Flipping one coordinate proves independence of the first $N-1$ characters. The only representations of $c_i$ are $\{i\}$ and its complement, giving

$$
 R_{c_i}(v)=\frac{v_i+v_{S\setminus\{i\}}}{1+v_S}.
$$

The identity uses the total division convention if evaluated outside the admissible window. Take $t_i=x$, $u_i=x s_i$, $0<x<1$, with $\prod_i s_i=-1$. Every proposed $y$ fails at some index by exactly $2x$ because the product of the realized characters is one. Each probe has deficit

$$
 R_{c_i}(t)-|R_{c_i}(u)|
   =\frac{2x^{N-1}(1-x^2)}{1-x^{2N}}
   \le 2x^{N-1}. \tag{3}
$$

For $N=2$ the compared signed moment is zero, included in the calculation. Since $K\to1$, (3) rules out a uniform inverse Hölder exponent larger than $1/(N-1)$ even near zero. More explicitly, `exponent_obstruction` refutes every smaller nonnegative integer power $k<N-1$ in a proposed estimate of the form $\max_i|t_i c_i(y)-u_i|^k\le C\max_j(R_{c_j}(t)-|R_{c_j}(u)|)$ by taking $x=1/(2C+2)$ for $C>0$. The arbitrary-real-exponent reading follows directly from the displayed family. No optimality claim is made for the constant in the general upper bound.

## 5. Checks and scope

The exploratory check used 2,000 exact rational comparisons on binary cubes of dimensions one to five, with up to eight interactions, including zero, repeated and trivial characters. It compared direct configuration sums with independently enumerated minimal and neutral sets. The proof does not depend on these tests. The code checks the abstract group statement, the binary coordinate construction, the circuit formulas and the explicit obstruction. Only the interpretation of the weights as Gibbs couplings, the elementary big-O reading and the real-exponent corollary are explanatory calculations here. No infinite-volume or critical-point claim follows from the fixed-size constants.

See the [module map and reproduction commands](../README.md), [declaration audit](../lean/Audit.lean) and [machine output](../verification/audit.txt).
