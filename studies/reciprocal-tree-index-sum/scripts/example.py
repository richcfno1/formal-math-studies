"""Exact, independent checks on unlabeled trees and on the double-star family."""
from fractions import Fraction as Q
from functools import lru_cache
import networkx as nx


@lru_cache(None)
def weight(d, e):
    # The rational function in the paper, expanded using the degrees directly.
    return 1 + (2*d*e-d-e-Q((d-1)*(e-1),d*e))/10


def values(tree):
    if not nx.is_tree(tree):
        raise ValueError("tree expected")
    weights = [weight(tree.degree[a],tree.degree[b]) for a,b in tree.edges]
    a,b = sum(weights),sum(1/x for x in weights)
    return a,b,a+b


def require(p):
    if not p:
        raise AssertionError("check failed")


def main():
    print("n,trees,below_path,above_star")
    total = below = above = 0
    for n in range(2,13):
        a,b,c = values(nx.path_graph(n))
        p,q,r = values(nx.star_graph(n-1))
        ntrees = low = high = 0
        for t in nx.nonisomorphic_trees(n):
            x,y,z = values(t)
            require(a <= x <= p and q <= y <= b)
            require(z-r < Q(99,10))
            ntrees += 1
            low += z < c
            high += r < z
        total += ntrees
        below += low
        above += high
        print(n,ntrees,low,high,sep=",")
    require(total==986)
    print("total",total,below,above,sep=",")
    for s in (1,2,3,10,100,1000):
        t = nx.Graph()
        t.add_edge(0,1)
        t.add_edges_from((i % 2,i) for i in range(2,2*s+2))
        gap = values(t)[2] - values(nx.star_graph(2*s+1))[2]
        require(max(0,Q(99,10)-Q(200,10+s)) < gap < Q(99,10))
        print("s =",s,"  gap =",gap)


if __name__ == "__main__":
    main()
