# Rank bounds and sharpness

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

Start with the [formal statement](../lean/Definition.lean). The adjacency matrix has rank $n-\eta$. Consequently the proposed replacement reduces to proving $\gamma\le 2+2(\operatorname{rank} A-\omega)$.

## Two applications of the rank estimate

Choose a maximum clique and two vertices in it. Together they dominate the clique and their neighbors. In the remaining set take a maximal independent set $I$. A minimal subfamily of $I$ covering the remaining vertices outside $I$ has a distinct private witness for each member. These witnesses yield independent columns in addition to the clique columns. Repeat the estimate with the roles reversed to cover $I$ itself. Each subfamily costs at most $\operatorname{rank} A-\omega$ vertices. The [bound](../lean/Bound.lean) follows by adding the original two vertices.

## Sharpness

For $q\ge2$ start with $q$ pairs of vertices forming a clique of size $2q$. For each pair add a separate copy of $K_{2,2}$. Join the first vertex of the pair to one side of this copy and the second vertex to the other side. The resulting graph has order $6q$, nullity $3q$ and clique and domination numbers $2q$. Its excess over the original bound is $q-2$. The case $q=1$ gives a separate constraint on the constant term.

See the [full argument](main.md) for the independent-column proof and the [coefficient classification](../lean/Answer.lean).
