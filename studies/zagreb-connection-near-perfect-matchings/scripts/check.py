"""Independent tree generation, full matching and distance calculations (stdlib)."""
from functools import lru_cache
from collections import deque

@lru_cache(None)
def rooted(n):
    return tuple(branches(n-1, n-1))

def branches(rem, cap, start=0):
    if rem == 0:
        yield ()
        return
    for size in range(min(rem, cap), 0, -1):
        children = rooted(size)
        for i in range(start if size == cap else 0, len(children)):
            for rest in branches(rem-size, size, i):
                yield (children[i],) + rest

def size(t):
    return 1 + sum(map(size,t))

def unlabelled(n):
    # A centroid has child subtrees of size at most n/2. If the order
    # is even, the two equal halves of a central edge have a fixed order.
    for t in branches(n-1,n//2):
        if 2*size(t[0]) == n and t[0] > t[1:]:
            continue
        yield t

def edges(t):
    G=[]
    def visit(t):
        x=len(G)
        G.append(set())
        for child in t:
            y=visit(child)
            G[x].add(y)
            G[y].add(x)
        return x
    visit(t)
    return G

def matching(G):
    # A maximum matching can always include a prescribed leaf edge.
    H=[row.copy() for row in G]
    todo=deque(x for x,row in enumerate(H) if len(row)==1)
    m=0
    while todo:
        u=todo.popleft()
        if not H[u]:
            continue
        v,=H[u]
        m+=1
        for w in H[v]:
            H[w].remove(v)
            if len(H[w])==1:
                todo.append(w)
        H[v].clear()
    assert not any(H)
    return m

def distances(G,x):
    d=[-1]*len(G)
    d[x]=0
    q=deque([x])
    while q:
        u=q.popleft()
        for v in G[u]:
            if d[v]<0:
                d[v]=d[u]+1
                q.append(v)
    assert min(d)>=0
    return d

def score(G):
    tau=[distances(G,x).count(2) for x in range(len(G))]
    return sum(tau[x]*tau[y] for x,adj in enumerate(G) for y in adj if x<y)

def canonical(G,x,p=-1):
    return tuple(sorted(canonical(G,y,x) for y in G[x] if y!=p))

def spider(k,r):
    return tuple(sorted([() for _ in range(r+1)]+[((),) for _ in range(k)]))

def check(n):
    m=(n-1)//2
    r=n-2*m
    model=spider(m-1,r)
    target=(m-1)*(m+r-1)*(m+r+1)
    assert matching(edges(model)) == m
    assert score(edges(model)) == target
    total=eligible=exact=hits=0
    best=0
    for tree in unlabelled(n):
        G=edges(tree)
        total+=1
        k=matching(G)
        if k<m:
            continue
        eligible+=1
        exact+=int(k==m)
        value=score(G)
        assert value<=target
        same=any(len(row)==m+r and canonical(G,x)==model for x,row in enumerate(G))
        assert (value==target)==same
        if same:
            assert k==m
            hits+=1
        else:
            best=max(best,value)
    assert hits==1
    print(n,m,r,total,eligible,exact,target,hits,best)
    return total

if __name__=="__main__":
    print("n m r trees matching>=m matching=m max hits runner-up")
    assert [check(n) for n in range(9,17)]==[47,106,235,551,1301,3159,7741,19320]
    for m in range(4,61):
        for r in range(9):
            G=edges(spider(m-1,r))
            assert matching(G)==m and score(G)==(m-1)*(m+r-1)*(m+r+1)
    print("Spiders: orders 2m+r, 4<=m<=60, 0<=r<=8 checked.")
