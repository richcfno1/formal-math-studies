"""Independent checks using actual vertex sets and degree certificates."""
from itertools import combinations, product
from math import prod


def expand(sizes):
    blocks, vertices = [], []
    for i,t in enumerate(sizes):
        block = [(i,j) for j in range(t)]
        vertices.extend(block)
        blocks.append(block)
    adj = {v:set() for v in vertices}
    edges = 0
    for i,X in enumerate(blocks):
        for u,v in product(X,blocks[(i+1)%len(blocks)]):
            adj[u].add(v)
            adj[v].add(u)
            edges += 1
    return adj, edges


def is_path(adj,S):
    degree = {x:len(adj[x] & S) for x in S}
    ends = [x for x in S if degree[x]==1]
    if len(ends)!=2 or any(d not in (1,2) for d in degree.values()):
        return False
    reached,queue = set(),[ends[0]]
    while queue:
        v = queue.pop()
        reached.add(v)
        queue.extend((adj[v] & S) - reached)
    return reached == S


def actual(sizes):
    adj,m = expand(sizes)
    total = sum(is_path(adj,set(S)) for S in combinations(adj,len(sizes)-1))
    return m,total


def formula(s):
    return (sum(x*s[i-1] for i,x in enumerate(s)),
            sum(prod(s[:i]+s[i+1:]) for i in range(len(s))))


def optimize(r,t):
    # Iterate all positive vectors meeting the budget. Adding one vertex
    # costs at least two edges, so sum(s_i-1) <= r*(t-1).
    budget = 2*r*t
    count = 0
    best = 0
    models = []

    def visit(s,b):
        nonlocal count,best,models
        if len(s)<2*r:
            for j in range(b+1):
                visit(s+[j+1],b-j)
            return
        m,c = formula(s)
        if m>budget:return
        count += 1
        if c>best:best,models=c,[]
        if c==best:models.append(s)
    visit([],r*(t-1))
    assert best==r*(t+1)*t**(r-1)
    assert models==[[1,t]*r,[t,1]*r] if t>1 else models==[[1,1]*r]
    print(f"C_{2*r}, edge budget {budget}, {count} feasible, optimum {best}")


if __name__=="__main__":
    for k in range(4,7):
        for s in product(range(3),repeat=k+1):
            assert actual(s)==formula(s)
    print("Checked all 3,159 vectors with entries 0 through 2 and 5 through 7 parts.")
    for r,t in [(3,3),(4,3),(5,2),(6,2)]:
        optimize(r,t)
    for t in range(1,4):
        m,c=actual([1,t]*5)
        assert m==10*t and c==5*(t+1)*t**4
        print(f"P9, {m} edges, {c} copies, conjectured leading term {4*t**5}")
