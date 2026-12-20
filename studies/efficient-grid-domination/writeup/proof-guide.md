# A guide to the proof

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

The [journal article](https://doi.org/10.61091/um124-11) counts sets in a fixed grid up to symmetry. [Figure 22 and Conjecture 7.1](https://combinatorialpress.com/article/um/volume%20124/12-efficiency-in-grid-graphs.pdf#page=14) are on p. 184. `Grid.count` uses the quotient by all graph automorphisms.

## Lattice construction

For a binary word $w$ of length $r$, extend $w(-1-i)=1-w(i)$ and $w(r+i)=1-w(r-1-i)$ for $0\le i<r$. On the lattice mark $(x,y)$ if either

- $x+y=4t+1$ and $x\bmod 2=w(t)$, or
- $y-x=4t+2$ and $x\bmod 2=1-w(t)$.

For a site of even coordinate sum, the first rule gives exactly two candidate neighbors lying on the same diagonal with opposite row parity. When the sum is odd the second rule gives such a pair. Thus exactly one neighbor is marked. The four side comparisons show that a site just across an edge of the square has the same mark as its interior neighbor. An unmarked vertex keeps its marked neighbor after restriction. A marked vertex has at most one marked neighbor. The word can be read off at $(0,4i+2)$, proving injectivity.

## Quotient estimate

A grid automorphism preserves Manhattan distance. A corner has a partner at maximum distance and only corners have such partners. An ordered pair of adjacent corners of the square has at most eight possible images. Distances to that pair determine a vertex uniquely. Thus each orbit has at most eight members, and $2^r\le8C(4r)$.

Substitute $r=2^{k-2}$ for $k\ge5$. Since $2^{k-2}>3+(k-1)$, we get $C(2^k)>2^{k-1}$. Theorem `Grid.counterexample` refutes the equality version.

## Lower-bound reading

`Reading.lean` lists representatives for four small sizes. The bit at $nx+y$ records occupancy. `Grid.verified` turns the Boolean local test into the original graph predicate. `Grid.side` proves the first row maps to a side in one of the eight orientations. For each pair of representatives the first row of one differs from all eight oriented sides of the other. `Grid.lower_of_certify` converts this test into a lower bound on the quotient cardinality. Thus `Grid.atLeast` covers every exponent $k\ge1$.
