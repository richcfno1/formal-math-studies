"""A scalar verification by game recursion, independent of the Lean bit operations."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod

x0=(1,1,1,1,5,6,8,9,10,17,17)
K=4

def ordered_box(caps):
    # Lexicographic order puts each sorted child before its parent.
    def visit(prefix):
        i=len(prefix)
        if i==len(caps):
            yield prefix
        else:
            for h in range(prefix[-1] if prefix else 0,caps[i]+1):
                yield from visit(prefix+(h,))
    return visit(())

def evaluate(ranks):
    if not ranks:
        return 0
    sinks=[r for r in ranks if not r%2]
    return 1+(min(sinks) if sinks else max(ranks))

@lru_cache(None)
def direct_pair(x):
    options=[]
    for i,j in combinations([a for a,v in enumerate(x) if v],2):
        y=list(x)
        y[i]-=1
        y[j]-=1
        options.append(direct_pair(tuple(y)))
    return evaluate(options)

def full_check():
    ranks={}
    edges=0
    child_hist=None
    n=len(x0)
    # Choices index actual heaps, even at equal heights. Duplicates are harmless.
    choices={m:list(combinations(range(n-m,n),K)) for m in range(n+1)}
    for x in ordered_box(x0):
        children=[]
        for i,j,k,l in choices[n-x.count(0)]:
            y=list(x)
            y[i]-=1
            y[j]-=1
            y[k]-=1
            y[l]-=1
            y.sort()
            children.append(ranks[tuple(y)])
        edges+=len(children)
        ranks[x]=evaluate(children)
        if x==x0:
            child_hist=Counter(children)
    print("Caps",x0)
    print("Labelled vectors",prod(a+1 for a in x0))
    print("Unit-compressed width",5*prod(a+1 for a in x0[4:]))
    print("Sorted vectors",len(ranks),"labelled choices across sorted vectors",edges)
    print("Histogram",sorted(Counter(ranks.values()).items()))
    print("Root moves",sorted(child_hist.items()))
    print("At rank 18",[x for x,r in ranks.items() if r==18])
    assert sum(child_hist.values())==comb(n,K)
    assert ranks[x0]==18 and [x for x,r in ranks.items() if r==18]==[x0]
    assert sum(x0)==K*(ranks[x0]+1)==76
    short={x:r for x,r in ranks.items() if sum(x)>=72}
    print("Near top by sum and rank",sorted(Counter((sum(x),r) for x,r in short.items()).items()))
    print("Values one decrement below the root",sorted((x,r) for x,r in short.items() if sum(x)==75))

def small(n,k):
    game={}
    for x in product(range(4),repeat=n):
        children=[]
        for indices in combinations([i for i,a in enumerate(x) if a],k):
            y=list(x)
            for i in indices:
                y[i]-=1
            children.append(tuple(y))
        game[x]=children
    # Literal rounds of sink deletion on the labelled graph.
    left=set(game)
    lab={}
    r=0
    while left:
        sinks={x for x in left if left.isdisjoint(game[x])}
        assert sinks
        preds={x for x in left if not sinks.isdisjoint(game[x])}
        lab.update(dict.fromkeys(sinks,2*r))
        lab.update(dict.fromkeys(preds,2*r+1))
        left-=sinks|preds
        r+=1
    for x in game:
        assert lab[x]==evaluate([lab[y] for y in game[x]])
        m=lab[x]
        assert k*m<=sum(x)
        assert lab[tuple(min(m,a) for a in x)]==m
        assert lab[tuple(sorted(x))]==m
    return len(game)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    print("Small labelled checks",sum(small(n,k) for n in range(2,7) for k in range(1,n+1)),flush=True)
    assert direct_pair((1,2,2,4))==3 and direct_pair((0,2,2,4))==4
    print("Rank increases from 3 to 4 after one token is removed at (1,2,2,4), k=2")
    full_check()
    print("PASS. Independent checks agree.")
