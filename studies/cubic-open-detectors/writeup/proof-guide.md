# Proof guide for error detection on cubic graphs

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

The source is Jean and Seo, [Ars Combinatoria 165 (2025)](https://doi.org/10.61091/ars165-05). The [two proposed bounds](https://combinatorialpress.com/article/ars/Volume%20165/on-error-detecting-open-locating-dominating-sets.pdf#page=13) are $21/22$ and $20/21$. The example exceeds the larger of the two.

## Reports and four-step walks

For $A_x=N(x)\cap S$, a report can omit at most one element of $A_x$. Excluding empty reports requires $|A_x|\ge2$. The intersection $A_x\cap A_y$ is possible at both locations precisely when both directed differences have cardinality at most one. This proves the source criterion.

In a cubic graph two common neighbors would violate the criterion, so the graph must be linear. If two omitted vertices $x,y$ have a common neighbor, this neighbor sees at most one detector. If $x,a,z,b,y$ is a walk between two distinct omissions, assume $a\ne b$. One of $a,b$ must have two private detectors. On that side the omitted vertex has to coincide with $z$, since otherwise only one of the three neighbors remains eligible. This gives a common neighbor of $x,y$, a contradiction.

Conversely, in a linear cubic graph with no four-step walk between distinct omissions, two omissions cannot share a neighbor. Thus every vertex sees at least two detectors. For a pair without a common neighbor this proves separation immediately. For a pair with a common neighbor, each side has exactly two private neighbors. Omitting a private neighbor on each side creates the prohibited walk. See `Detect.Graph.characterization`.

## Diameter criterion

In a bipartite graph four-step walks stay within a side. One omission on each side always works if the graph is cubic and linear. If the diameter is at most five, every same-side pair can be joined by an even walk of at most four steps, and backtracking brings its length to four. Hence at most two omissions are possible. Conversely, a same-side pair without such a walk could be omitted along with any opposite-side vertex. If no such pair exists, a walk of length five suffices for opposite-side vertices, by prepending one edge. This proves `Detect.Graph.extremal`.

## Witness

Use vertices $(s,i,u)$ for $s=L,R$, $i=0,1,2,3$, $u$ modulo seven. Join $(L,i,u)$ to $(R,j,u+W_{ij})$ for $i\ne j$. Dashes stand for absent edges.

| |0|1|2|3|
|---|---|---|---|---|
|0|—|0|0|0|
|1|0|—|0|1|
|2|0|0|—|3|
|3|3|2|0|—|

The graph is simple and cubic. Translate the first level to zero. For every remaining ordered pair $(s,i,0),(s,j,d)$, the finite check in `Detect.Lift.routes` supplies three intermediate group indices for a four-step walk. The finite check in `Detect.Lift.seams` verifies linearity for distinct vertices in each part. Both are checked in Lean by reduction. Opposite-side neighbor lists are disjoint.

The diameter criterion forces the minimum size $56-2=54$. The $28^2$ choices of opposite-side omissions yield different sets and exhaust all optima. Thus the minimum density is $54/56=27/28$, strictly greater than both bounds.

The example concerns detector density. The order and diameter parameters themselves occur in [earlier work surveyed by Miller and Širáň](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS14/pdf/#page=36).
