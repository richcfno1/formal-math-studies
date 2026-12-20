# A cone counterexample to the chordal Wiener orientation conjecture

**Proof outline, verified in Lean.** The target is Conjecture 4.5 of Knor, Škrekovski and Tepeh, [Selected topics on Wiener index, Ars Math. Contemp. 24, #P4.07 (2024)](https://doi.org/10.26493/1855-3974.3077.63a), [published PDF p. 8](https://dirros.openscience.si/Dokument.php?id=29457&lang=slv#page=8), [arXiv Conjecture 18](https://arxiv.org/pdf/2303.11405#page=9). The same question appears as Conjecture 8.5 in [their 2016 paper](https://dlib.si/stream/URN%3ANBN%3ASI%3ADOC-IQX3HB6W/559c64df-25b6-4c59-861b-d26f0e4f8eb7/PDF#page=17). The Wiener index sums directed distances over all ordered vertex pairs, setting the distance to zero in the absence of a directed path. The conjecture asserts that for every 2-connected chordal graph some strongly connected orientation attains the maximum over all orientations.

## Construction and lower bound

Take n=2m sufficiently large (for example n≥10²⁰), N=n+1, and let G be a cone with apex z over the square of the n-vertex path. It remains connected on deletion of any vertex, since after deleting z it contains a spanning path and otherwise it contains a spanning star. In a cycle of length at least four involving z the hub supplies a chord. In a cycle avoiding z the neighbors of the least path index are adjacent, again giving a chord.

Write Aᵢ=2i and Bᵢ=2i+1 for 0≤i<m. Orient all edges at z away from z, the A-path downwards and the B-path upwards. Orient every remaining edge from B to A with the sole exception A₀→B₀. A directed Hamiltonian cycle on the base is A₀,B₀,…,Bₘ₋₁,Aₘ₋₁,…,A₁,A₀. Every arc in the base changes the layer by at most one. For i<j and each of the four ordered pairs (Aᵢ,Aⱼ), (Bⱼ,Bᵢ), (Aᵢ,Bⱼ), (Aⱼ,Bᵢ), a directed walk is forced through layer 0, hence has length at least i+j. For the four reversed pairs the distance is at least j−i. Thus the total for two layers is at least 8j. Summation gives W≥8∑_{0≤j<m}j² ≥ n³/3−n².

## Strong orientations of cones

In any strong orientation put h(u)=(d(u,z)−1)₊, k(u)=(d(z,u)−1)₊, t=h+k. At each vertex at most one of h,k is positive. Then
$$d(u,v) ≤ h(u)+k(v)+2.$$
For each u, a shortest walk to z supplies a vertex v at every positive level h(v)=j≤h(u), with d(u,v)=h(u)−j, saving at least j compared to this bound. Reversing arcs gives the analogous savings in columns where 0<k(u)≤k(v). These savings are disjoint, and also separate from the additional slack
$$T(u,v) = h(u)+k(v)+2-d(u,v) \quad\text{if }0<h(u)<h(v),$$
with T zero elsewhere. Hence for F(i)=Ni−i(i+1)/2,
$$W+\sum T ≤ 2N²+\sum F(t(u)).$$
Let M=max t and reverse all arcs if needed so h attains M. A geodesic ending at z contains xᵢ with h(xᵢ)=i, 1≤i≤M, with arcs xᵢ₊₁→xᵢ. Thus M≤n. By monotonicity,
$$\sum F(t(u)) ≤ \sum_{i=1}^M F(i)+(n-M)F(M) = \sum_{i=1}^n i²-\sum_{i=1}^{n-M}i².$$
If W≥n³/3−n², we conclude that ∑T+∑_{i=1}^{n−M}i² ≤ 4n² for n≥20. In particular n−M≤n/10000 for n≥10²⁰.

## Extra savings

Call a base vertex bad if it is outside the geodesic levels 1,…,M, has level at most n/10000, or has row sum ∑ᵥ T(u,v)≥500000n. There are at most n/10000+n/10000+n/125000 bad base vertices. The base has maximum degree four, so the union of closed base neighborhoods of bad vertices contains fewer than n/800 vertices. Call a level clean if its vertex lies outside this union.

For every clean i<M, the base edge xᵢ₊₁→xᵢ belongs to a triangle with its third vertex xₜ in the base. This vertex is on the geodesic and good by cleanliness. If t<i then the edge xₜxᵢ₊₁ must be directed xₜ→xᵢ₊₁, since the other direction shortens the geodesic. If t>i+1 we have xᵢ→xₜ for the same reason. In either case there is an arc xₐ→xᵦ with a≤i<i+1≤b, originating at a good level. Its gap is at most L=10¹⁰. Otherwise xₐ could reach xᵦ,…,xᵦ₋ₗ₊₁ in at most L steps using the arc followed by descent, saving at least n/20000 per target, contradicting the good row condition. Descending to a, jumping to b and descending to i+1 therefore gives d(xᵢ,xᵢ₊₁)≤L.

Among starting levels i≥n/2 with i+100≤M, at least n/4 have all levels i,…,i+99 clean, since each excluded level removes at most 100 starts. For each such i, the next 100 vertices are reachable within 100L≤n/4 steps. Thus each of 100 targets saves n/4 in that row. These rows contribute at least 100n²/16 > 4n², a contradiction. No strongly connected orientation can attain the displayed lower bound.

## Status check

Literature queries for “chordal”, “Wiener index”, “strongly connected”, “orientations”, “counterexample”, and the three authors together found the two journal statements and other results on different questions. In particular the recent minimum-Wiener-index forcing results concern the opposite extremum. No prior resolution found in these searches. This is provisional evidence, not a priority claim.
