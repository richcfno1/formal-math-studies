"""Rooted-tree DP and exhaustive DD2 decompositions. Uses only the Python standard library."""
from functools import lru_cache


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


def values(G,mode):
    # Rooted-tree DP over the bits at the parent and current vertex.
    # The two capped counters count selected and omitted neighbours.
    def visit(x,parent):
        kids=[visit(y,x) for y in G[x] if y!=parent]
        tab={}
        for here in [0,1]:
            for above in [0,1]:
                p=0 if parent is None else above
                q=0 if parent is None else 1-above
                states={(p,q):here}
                for K in kids:
                    new={}
                    for (i,j),cost in states.items():
                        for h in [0,1]:
                            key=min(i+h,2),min(j+1-h,2)
                            new[key]=min(new.get(key,10**9),cost+K[here,h])
                    states=new
                def valid(i,j):
                    if not here:
                        return i>=1
                    return mode==0 or (mode==1 and j==0) or j>=2
                tab[above,here]=min((c for (i,j),c in states.items() if valid(i,j)),
                                    default=10**9)
        return tab
    return min(visit(0,None).values())

def pairings(G):
    # Enumerate every DD2 colouring. A degree-one vertex cannot be red.
    leaves={x for x,row in enumerate(G) if len(row)==1}
    required=set().union(*(G[x] for x in leaves))
    free=list(set(range(len(G)))-required-leaves)
    if required & leaves:
        return
    for m in range(1<<len(free)):
        D=required|{x for i,x in enumerate(free) if m>>i&1}
        if all((len(Y-D)>=2 if x in D else bool(Y&D)) for x,Y in enumerate(G)):
            yield D

def decompositions(G):
    candidates=set()
    for D in pairings(G):
        edges={(x,y) if x<y else (y,x) for x in D for y in G[x]-D}
        mandatory=set()
        for x in range(len(G)):
            inc={e for e in edges if x in e}
            if len(inc)==1+(x in D):
                mandatory |= inc
        opt=list(edges-mandatory)
        for bits in range(1<<len(opt)):
            F=mandatory|{edge for i,edge in enumerate(opt) if bits>>i&1}
            if all(sum(x in e for e in F)>=1+(x in D) for x in range(len(G))):
                candidates.add(frozenset(F))
    for F in candidates:
        if not any(K<F for K in candidates):
            yield F

def forest_data(F,n):
    # Check component shapes by rooted tree isomorphism, independent of the proof.
    G=[set() for _ in range(n)]
    for x,y in F:
        G[x].add(y)
        G[y].add(x)
    def form(x,p=-1):
        return tuple(sorted(form(y,x) for y in G[x] if y!=p))
    def accepted():
        for y in seen:
            root=form(y)
            if len(root)>=2 and all(z==() for z in root):
                return True
            if root and all(z==((),) for z in root):
                return True
            if len(root)==2 and all(z and all(v==((),) for v in z) for z in root):
                return True
        return False
    rest=set(range(n))
    gamma=0
    while rest:
        x=min(rest)
        seen={x}
        stack=[x]
        while stack:
            z=stack.pop()
            for y in G[z]-seen:
                seen.add(y)
                stack.append(y)
        rest-=seen
        if not accepted():
            return False,None
        ids={y:i for i,y in enumerate(sorted(seen))}
        gamma+=values([{ids[x] for x in G[y]} for y in sorted(seen)],0)
    return True,gamma

def brute(G):
    g=c=len(G)
    N=[sum(1<<w for w in A) for A in G]
    for D in range(1<<len(G)):
        if D.bit_count()>=c:
            continue
        if any(not (D>>x&1) and not D&A for x,A in enumerate(N)):
            continue
        g=min(g,D.bit_count())
        if all(not D>>x&1 or (A&~D).bit_count()!=1 for x,A in enumerate(N)):
            c=D.bit_count()
    return g,c

def check(n):
    total=good=failed=unique=0
    for tree in unlabelled(n):
        total+=1
        G=edges(tree)
        g,c=values(G,0),values(G,1)
        if n<=11:
            assert (g,c)==brute(G)
        L=[forest_data(F,n) for F in decompositions(G)]
        assert (g==c)==any(ok and val==g for ok,val in L)
        if any(ok for ok,val in L):
            good+=1
            if g<c:
                failed+=1
                unique+=int(len(L)==1)
    print(n,total,good,failed,unique)
    return total

def family(t,r):
    return edges((((),),)*t + (((((),()),),),)*r)

if __name__=="__main__":
    print("n trees with-good-decomposition failures failures-with-unique-decomposition")
    assert [check(i) for i in range(2,14)]==[1,1,2,3,6,11,23,47,106,235,551,1301]
    print("All orders through 13 passed the corrected criterion.")
    print("Direct minimization over all subsets and tree DP agree through order 11.")
    print("t r n gamma gammaCer min-DD2-red")
    for t in range(1,25):
        for r in range(2,26):
            G=family(t,r)
            assert len(G)==1+2*t+5*r
            g,c,p=(values(G,i) for i in range(3))
            assert g==t+r+1 and c-g==min(t,r-1) and p==t+2*r
            if (t,r) in [(1,2),(1,4),(2,3),(4,3),(10,11),(24,25)]:
                print(t,r,len(G),g,c,p)
    print("576 family instances passed.")
