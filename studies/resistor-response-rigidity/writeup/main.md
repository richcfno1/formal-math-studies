# What scalar load measurements determine

## 1. Inverse problem and main result

Hold one source at potential $1$ and one terminal at $0$. The remaining vertices are labelled by a finite set $V$. Each tap $i$ has an unknown feed conductance $a_i>0$ to the source, an unknown leakage conductance $\ell_i\ge0$ to ground, and a controllable extra conductance $g_i\ge0$ to ground. Between taps $i,j$ put conductance $c_{ij}=c_{ji}\ge0$ with $c_{ii}=0$. An unknown direct source-to-ground conductance $d\ge0$ is allowed. Only source current $F(g)$ is measured.

The observations begin with an exact reference record consisting of $F(0)$, $F(e_i)$ and $F(e_i+e_j)$ for distinct $i,j$. Here $e_i$ is the coordinate vector. In Lean `pair i i` denotes a singleton, so repeating an index never doubles the load.

For each additional row $j$ in a finite index set $R$, prescribe a mask $S_j\subseteq V$ and a binary background $z_j$. Put $0<g_{ji}<1$ on the mask and $g_{ji}=z_{ji}$ outside. All chosen settings are known and remain fixed when comparing candidate networks. The word of a candidate is the vector of its additional readings, indexed by $R$.

**Question formulated for this study.** Can one decide from the masks alone whether every such schedule permits unique recovery of the full labelled network under $e$ erasures and up to $f$ arbitrary replacements of additional readings?

For a signing $\sigma\in\{-,0,+\}^V$, a row is *forced* if its mask meets precisely one of the positive and negative sets. In particular, a mask meeting only zeros is unforced. Write $w(\sigma)$ for the number of forced rows, including repetitions.

**Uniform calibration theorem** (`universal_correction`). For any prescribed binary backgrounds the answer is affirmative exactly when

$$
 w(\sigma)>e+2f \quad\text{for every nonzero signing }\sigma.
$$

**Fixed pair theorem** (`pair_correction`). Suppose each mask is a singleton or a pair, with a single intermediate value used across each row. Then the same criterion is necessary and sufficient for that particular schedule. The common value can vary between rows.

**Complete pair theorem** (`complete_radius`). With all unordered distinct pairs used once, $n=|V|\ge5$ and equal settings within each row, the criterion reduces to $e+2f<n-1$.

The Lean representation `Coverage` quantifies over distinct real vectors $x,y$, using the signs of $x_i-y_i$. Every signing can be encoded by taking $y=0$ and entries of $x$ in $\{-1,0,1\}$. Using the universal inequality avoids taking a minimum over the empty collection when $V$ is empty. In that case the reference reading already determines the bypass.

## 2. From the circuit to a comparison identity

Write $L$ for the open nodal operator. For $x\in\mathbb R^V$,

$$
 (Lx)_i=(a_i+\ell_i)x_i+\sum_j c_{ij}(x_i-x_j).
$$

Let $L_g=L+\operatorname{diag}(g)$. The voltage $u^g$ and the measured current satisfy

$$
 L_g u^g=a,\qquad F(g)=d+\sum_i a_i(1-u^g_i).
$$

If $L_g x\ge0$ and $x$ had a negative minimum, the equation at that vertex would have strictly negative left side. This comparison principle gives injectivity by considering both signs of a kernel vector. Finite dimensionality gives surjectivity. Applying comparison to $u^g$ and $1-u^g$ gives $0\le u_i^g\le1$. A zero coordinate would give a nonpositive left side against $a_i>0$, so $u_i^g>0$. In the formalization `solve` uses a default outside the nonnegative orthant. Every use of its defining equation supplies a nonnegativity proof.

Symmetry of $c$ gives reciprocity. Testing the equation for $u^g$ against $u^h$ and the equation for $u^h$ against $u^g$ gives the exact finite difference

$$
 F(g)-F(h)=\sum_i (g_i-h_i)u_i^g u_i^h .
$$

In particular the global bound $|F(g)-F(h)|\le\sum_i|g_i-h_i|$ gives continuity along every passive line segment. No inverse-matrix differentiation is needed.

Put $b=u^0$ and $T=L^{-1}$. The crucial normalization is

$$
 U_{ij}=\frac{T_{ij}+\delta_{ij}}{b_i b_j},
 \qquad q_i=b_i g_i u_i^g.
$$

Every denominator is positive. The vector $q$ vanishes exactly where $g$ does. Reciprocity with $h=0$ and the identity $u^g=b-T\operatorname{diag}(g)u^g$ imply

$$
 \sum_i q_i=F(g)-F(0),\qquad
 (Uq)_i=1-\frac{(1-g_i)u_i^g}{b_i}.
$$

Take a second candidate with parameters denoted by primes. Pair the equation for $U'q'$ with $q$, then subtract the pairing of $Uq$ with $q'$. Symmetry yields the identity formalized by `contrast_eq`.

$$
\begin{aligned}
 [F(g)-F(0)]-[F'(g)-F'(0)]
 &=\sum_{i,j} (U'_{ij}-U_{ij})q_i q'_j\\
 &\quad+\sum_i g_i(1-g_i)u_i^g {u'}_i^g
 \left(\frac{b_i}{b'_i}-\frac{b'_i}{b_i}\right).
\end{aligned}
$$

The first sum detects the normalized Green matrix. The second detects the residual voltage ambiguity. These two functions of the load vanish in different experiments.

## 3. The exact binary invariant

At a binary setting the second sum vanishes. On a singleton, equality of current increments therefore fixes $U_{ii}$ because $q_iq'_i>0$. With the diagonals fixed, on a pair the first sum is

$$
 (U'_{ij}-U_{ij})(q_i q'_j+q_j q'_i).
$$

The second factor is positive. Thus the reference record determines $(F(0),U)$. Conversely this pair determines all binary readings by the same identity. This is the equivalence in `match_iff` and `binary_iff`. The proof compares two candidates and needs no choice of a root of a quadratic.

Suppose the open voltages agree as well. Then $T=\operatorname{diag}(b)U\operatorname{diag}(b)-I$ agrees, hence so does $L$. Its off-diagonal entries give $-c_{ij}$, the vector $Lb$ gives $a$, the row sums give $a+\ell$, and $F(0)$ determines $d$. Lean proves network equality including the entire edge function (`recover`). When leakages are known to vanish, $L1=a$ forces $b=1$, so the reference record alone is sufficient (`no_leak`).

## 4. Fixed-candidate interpolation

From now on compare networks with the same reference record. Only the second sum survives. For $0<g_i<1$ its summand has the sign of $b_i-b'_i$. At binary coordinates it vanishes. Write $\sigma_i$ for that sign.

* A forced mask gives a nonzero current difference for every legal setting, in the forced direction.
* A mask meeting neither sign gives identical readings at every legal setting.
* A mask meeting both signs allows every sufficiently small signed current difference, including zero.

For the last assertion let $P$ contain the positive taps of the mask and let $N$ contain its other taps. Begin with the prescribed background and replace the entries on $N$ by $1/2$. The difference is strictly negative. Replacing only the entries on $P$ by $1/2$ makes it strictly positive. Interpolate along the segment between these two experiments. Its endpoints need not use the full mask, but **every interior point uses exactly the full mask**. This follows coordinatewise from interpolation of a binary value and $1/2$. The intermediate value theorem on the open interval now realizes the entire open interval between the signed endpoint differences (`mixed_interval`).

For any fixed pair and any fixed binary backgrounds, the smallest possible number of differing additional readings is consequently $w(\sigma)$. Even the set of differing rows can be made exactly the forced set (`attain_distance`). This conclusion uses independent choice of intermediate settings in different rows.

## 5. Physical realizability of adversarial signings

An abstract sign obstruction would give only one direction of the design theorem. The following passive family supplies its converse. Disconnect all tap-to-tap edges. At each tap choose one of two arms, adding the indicated contribution to the bypass.

| Arm | Feed | Leak | Bypass contribution | Open voltage |
| --- | ---: | ---: | ---: | ---: |
| High | $1/7$ | $0$ | $1/4$ | $1$ |
| Low | $1/2$ | $1/2$ | $0$ | $1/2$ |

An arm contributes $d_i+a_i(1-a_i/(a_i+\ell_i+g_i))$. In both cases its value is $1/4$ at zero and $3/8$ at one. Thus all $2^n$ configurations share a common binary record. To realize a prescribed signing, use high versus low for $+$, low versus high for $-$ and low in both candidates for $0$. A nonzero signing gives distinct networks. This proves necessity in `universal_distance` by applying the interpolation argument to these witnesses.

A stronger cancellation works on pairs. If the two active taps carry opposite signs, they interchange the two arms. Applying a common setting to both makes their *total* contribution identical for the two candidates, for any such setting. Unchanged taps and binary backgrounds agree automatically. This proves `duo_exact`, which removes the need to vary the schedule adversarially for the pair theorem. For larger mixed masks or unequal pair settings, necessity in the uniform theorem does not assert failure of each possible schedule.

## 6. Correction radius and a complete design

Let two calibration words differ in $D$ places. An observed word can agree with both up to $e$ erasures and $f$ substitutions per candidate precisely when $D\le e+2f$. Necessity follows by covering the disagreement set with the erased positions and the two error sets. For sufficiency erase up to $e$ of the disagreements and divide the rest into sets of size at most $f$. Copy the first word on one part and the second on the other. This construction gives an actual ambiguous record (`confusable_iff`). Applying it inside each reference class proves the two correction theorems.

For the complete pair design, let $p,q$ count the positive and negative taps. Put $s=p+q$ and $n=|V|$. Counting ordered pairs first, remove the zero-zero pairs and both orders of a mixed pair. The remaining diagonal contributes $s$ and all other surviving pairs occur twice. Thus `count_formula` gives

$$
 2w=n^2-(n-s)^2-2pq-s.
$$

One marked tap gives $w=n-1$. For $2\le s\le n$ the inequality $4pq\le s^2$ gives $4w\ge s(4n-3s-2)$. The difference of this lower bound from $4(n-1)-1$ is

$$
 3(s-2)(n-s)+(s-2)(n-5)+3(n-s)+(n-5).
$$

Every summand is nonnegative for $n\ge5$. Integrality gives $w\ge n-1$, with the extra unit in the inequality handling the endpoint $n=5$. For four taps a balanced split has only two forced rows, so the restriction on $n$ matters.

With five taps there are sixteen trusted readings and ten additional pair readings. At the common setting $1/2$ with the other taps open, one erasure and one replacement can always be corrected. Two replacements can make distinct candidates fit the same record. This instance is proved in `five_taps`.

## 7. Scope and prior work

The external loaded-admittance formula appears in [Fiori and Wang, equations (3)–(4)](https://doi.org/10.3390/en16062585). The single-load update in [del Hougne, Supplement SII, equations (S2)–(S3)](https://arxiv.org/html/2403.08074v1) motivates studying residual ambiguities when only two load states are available. That work treats reciprocal wave systems. The sign constraints and single-source measurements here describe a narrower physical setting.

For $d=1$ the mask condition `Coverage` is the familiar signing test for an L-matrix applied to the transposed incidence pattern. See [Brualdi and Shader, Chapter 2](https://doi.org/10.1017/CBO9780511574733.003). The circuit equations couple the coefficients within each observation, so a formal linear sign test alone would not establish either the fixed-pair interpolation or the passive realization of every obstruction.

These notes concern unique determination of the labelled model. Unlabelled hidden vertices, zero feed conductances and errors in the trusted reference measurements are outside the theorem. The forward Lipschitz bound does not supply an inverse condition number. The proof of unique recovery under corruption is information-theoretic and makes no assertion about efficient decoding or finite-precision conditioning.
