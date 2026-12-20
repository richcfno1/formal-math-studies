"""Independent exact search on every unlabeled tree through 12 vertices."""
from fractions import Fraction as Q
from itertools import combinations
import networkx as nx


def total_minimum(T):
    vertices = list(T)
    whole = set(vertices)
    for size in range(2, len(vertices)+1):
        for subset in combinations(vertices, size):
            if set().union(*(T[v] for v in subset)) == whole:
                return size
    raise ValueError("No total dominating set")


def gap(T):
    n, t = len(T), total_minimum(T)
    H = sum(Q(2,T.degree[u]+T.degree[v]) for u,v in T.edges)
    F = Q(2*n-3*t+1,n-t+1)+Q(t-1,2)*(Q(2,n-t+2)+Q(7,6))
    assert 12*H >= 7*t+10-Q(24,n)
    assert F-H <= Q(7,12)-Q(3,(n-1)*n)
    return t,F-H


def main():
    count, bad, odd_bad = 0, 0, 0
    print("n  trees  violations  largest_gap  maximizers")
    for n in range(2,13):
        data = [gap(T) for T in nx.nonisomorphic_trees(n)]
        maximum = max(v for _,v in data)
        assert maximum == Q(7,12)-Q(3,(n-1)*n)
        violations = sum(v>0 for _,v in data)
        odd_bad += sum(v>0 and t%2 for t,v in data)
        print(n,len(data),violations,maximum,sum(v==maximum for _,v in data))
        count += len(data)
        bad += violations
    for s in range(2,10):
        T = nx.path_graph(5)
        T.add_edges_from((0,i+5) for i in range(s))
        assert gap(T) == (4,Q(1,12)-Q(1,(s+2)*(s+3)))
    print("trees",count,"violations",bad,"of odd total domination number",odd_bad)


if __name__ == "__main__":
    main()
