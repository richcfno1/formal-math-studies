"""Direct graph checks with exact elimination and recursive set cover."""
from fractions import Fraction
from functools import lru_cache
import networkx as nx


def family(q):
    G = nx.complete_graph(2*q)
    for i in range(q):
        x = [2*q+4*i,2*q+4*i+1]
        y = [2*q+4*i+2,2*q+4*i+3]
        G.add_edges_from((2*i,u) for u in x)
        G.add_edges_from((2*i+1,v) for v in y)
        G.add_edges_from((u,v) for u in x for v in y)
    return G


def nullity(G):
    basis = {}
    for u in G:
        row = [Fraction(int(G.has_edge(u,v))) for v in G]
        for col, val in enumerate(row):
            if val == 0:
                continue
            if col in basis:
                for j in range(col,len(row)):
                    row[j] -= val*basis[col][j]
            else:
                basis[col] = [x/val for x in row]
                break
    return len(G)-len(basis)


def domination(G):
    vertices = list(G)
    bit = {v:1<<i for i,v in enumerate(vertices)}
    mask = {v:bit[v]+sum(bit[u] for u in G[v]) for v in vertices}
    @lru_cache(None)
    def optimum(remaining):
        if not remaining:
            return 0
        u = min((v for v in vertices if bit[v]&remaining), key=G.degree.__getitem__)
        return 1+min(optimum(remaining&~mask[v]) for v in [u,*G[u]])
    return optimum(sum(bit.values()))


def values(G):
    assert nx.is_connected(G)
    e, w, g = nullity(G), max(map(len,nx.find_cliques(G))), domination(G)
    assert 2*e+2*w+g <= 2*len(G)+2
    return e,w,g


def main():
    print("q  n  eta  omega  gamma  excess over n+2")
    for q in range(1,9):
        G = family(q)
        e,w,g = values(G)
        assert (e,w,g) == (4 if q==1 else 3*q,2*q,2*q)
        print(q,len(G),e,w,g,e+w+g-len(G)-2)
    graphs = [G for G in nx.graph_atlas_g() if len(G)>=2 and nx.is_connected(G)]
    v = [(len(G), *values(G)) for G in graphs]
    print("connected graphs of orders 2 through 7:",len(v))
    print("counterexamples in atlas:", sum(e+w+g>n+2 for n,e,w,g in v))


if __name__ == "__main__":
    main()
