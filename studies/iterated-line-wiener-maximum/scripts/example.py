"""Ordinary unordered-pair and line-graph checks without external dependencies."""
from itertools import combinations, permutations
from collections import deque
from fractions import Fraction


def iterate(G):
    V, E = G
    return E, {frozenset((e, f)) for e, f in combinations(E, 2) if e & f}


def metric(G):
    V, E = G
    neighbors = {v:set() for v in V}
    for e in E:
        assert e <= V and len(e)==2
        u, v = e
        neighbors[u].add(v)
        neighbors[v].add(u)
    values = {}
    for x in V:
        seen = {x:0}
        queue = deque([x])
        while queue:
            u = queue.popleft()
            for v in neighbors[u]:
                if v not in seen:
                    seen[v] = seen[u]+1
                    queue.append(v)
        assert set(seen)==V
        for v in V:
            if x!=v:
                values[frozenset((x,v))] = seen[v]
    return values


def path(p):
    return set(p), {frozenset((u, v)) for u,v in zip(p, p[1:])}


def main():
    nodes = set(range(4))
    K = nodes, {frozenset(e) for e in combinations(nodes,2)}
    copies = [path(p) for p in permutations(nodes)]
    for k in range(4):
        d = metric(K)
        matrices = [metric(G) for G in copies]
        WK = sum(d.values())
        WP = sum(matrices[0].values())
        assert all(sum(B.values())==WP for B in matrices)
        for e in d:
            avg = Fraction(sum(B.get(e,0) for B in matrices),len(matrices))
            assert avg<= Fraction(10,6)*d[e]
            if k:
                assert avg+Fraction(4,6)<= Fraction(10,6)*d[e]
        print(k,len(K[0]),WK,len(copies[0][0]),WP,Fraction(WK,6),Fraction(WP,10))
        K = iterate(K)
        copies = [iterate(G) for G in copies]


if __name__=="__main__":
    main()
