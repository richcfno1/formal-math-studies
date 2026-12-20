"""Independent finite tests by enumeration of three-subsets. Requires NetworkX."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt, comb
import networkx as nx

# OEIS A000055 and A001349, starting at n=6.
TREE_COUNTS = [6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867]
CONNECTED_COUNTS = [112, 853]
SCALE = 10**12


def require(cond, context):
    if not cond:
        raise ArithmeticError(context)


@lru_cache(None)
def root_bounds(r):
    v = r*SCALE*SCALE
    a = isqrt(v)
    return a, a + (a*a != v)


def compare(A, B):
    """Both arguments record multiplicities of square roots, which may be signed."""
    if A == B:
        return 0
    diff = A.copy()
    diff.subtract(B)
    lo = hi = 0
    for r, k in diff.items():
        a,b = root_bounds(r)
        lo += k*(a if k>0 else b)
        hi += k*(b if k>0 else a)
    if lo > 0:
        return 1
    if hi < 0:
        return -1
    raise ArithmeticError(("Inconclusive intervals", A, B, lo, hi))


def triple_cost(G):
    # Work from the induced adjacency relation directly. No walk or wedge counts.
    vertices = list(G)
    d = dict(G.degree)
    sq = {v: d[v]**2 for v in vertices}
    neighbors = {v: set(G[v]) for v in vertices}
    totals = Counter()
    for a,b,c in combinations(vertices,3):
        if (b in neighbors[a])+(c in neighbors[a])+(c in neighbors[b]) >= 2:
            totals[sq[a]+sq[b]+sq[c]] += 1
    return totals


@lru_cache(None)
def model(n, D):
    # A path on n-D+1 vertices and D-1 new leaves at its first vertex.
    G = nx.path_graph(n-D+1)
    G.add_edges_from((0,i) for i in range(n-D+1,n))
    require(len(G)==n and max(dict(G.degree).values())==D, ("model",n,D))
    return G


@lru_cache(None)
def formula(n, D):
    return Counter({D*D+2:comb(D-1,2), D*D+5:D-1, D*D+8:1, 9:1, 12:n-D-3})


def audit(G, tree):
    n = len(G)
    A = triple_cost(G)
    deg = dict(G.degree)
    first = compare(A,Counter({9:2,12:n-4}))
    second = compare(A,formula(n,3))
    require(first >= 0, ("path minimum",G.edges))
    if first == 0:
        require(nx.is_isomorphic(G,nx.path_graph(n)), ("path tie",G.edges))
    else:
        require(second >= 0, ("runner-up",G.edges))
    if second == 0:
        require(nx.is_isomorphic(G,model(n,3)), ("second tie",G.edges))
    ties = set()
    roots = 0
    for x,D in deg.items():
        if D < 3:
            continue
        if D+3 <= n:
            s = compare(A, formula(n,D))
            require(s >= 0, ("degree bound",D,G.edges))
            if s==0:
                require(nx.is_isomorphic(G,model(n,D)), ("degree tie",D,G.edges))
                ties.add(D)
        if tree and D+2 <= n:
            roots += 1
            q = sum(deg[y] >= 2 for y in G[x])
            E = sum(max(0,d-2) for z,d in deg.items() if x!=z)
            B = formula(n,D).copy()
            B[D*D+8] += q-1
            B[12] -= 2*(q-1)
            B[9] += q-1
            B[4] += E
            require(compare(A,B) >= 0, ("stability",x,G.edges))
    return int(first==0), int(second==0), ties, roots


def run(n, graphs, tree):
    count = paths = seconds = roots = 0
    ties = Counter()
    require(triple_cost(nx.path_graph(n)) == Counter({9:2,12:n-4}), ("path",n))
    for D in range(3,n-2):
        require(triple_cost(model(n,D))==formula(n,D), ("formula",n,D))
    for G in graphs:
        x,y,z,w = audit(G,tree)
        paths += x
        seconds += y
        ties.update(z)
        roots += w
        count += 1
    expect = (TREE_COUNTS if tree else CONNECTED_COUNTS)[n-6]
    require(count==expect and paths==seconds==1, ("counts",n,count,paths,seconds))
    require(ties == Counter(range(3,n-2)), ("fixed degree ties",n,ties))
    print("trees" if tree else "atlas", n,count,paths,seconds,len(ties),roots,flush=True)
    return count,roots


def main():
    p = ArgumentParser()
    p.add_argument("--limit", type=int, choices=range(6,19), default=15)
    k = p.parse_args().limit
    print("NetworkX",nx.__version__,"precision",SCALE)
    print("class n count path second fixed_degree_ties stability_roots")
    total = positions = 0
    for n in range(6,k+1):
        count,roots = run(n,nx.nonisomorphic_trees(n),True)
        total += count
        positions += roots
    for n in (6,7):
        run(n,(G for G in nx.graph_atlas_g() if len(G)==n and nx.is_connected(G)),False)
    print("PASS",total,"trees,",positions,"tree roots,",sum(CONNECTED_COUNTS),"connected atlas graphs")


if __name__=="__main__":
    main()
