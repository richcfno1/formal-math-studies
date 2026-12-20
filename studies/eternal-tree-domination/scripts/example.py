"""Independent checks of the two quantifier orders. No external dependencies."""
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations


def rooted(adj,r,prev=-1):
    return tuple(sorted(rooted(adj,v,r) for v in adj[r] if v!=prev))


def unlabeled(limit):
    trees=[((),)]
    yield from trees
    for n in range(1,limit):
        more={}
        for a in trees:
            for i in range(n):
                b=list(a)
                b[i]=(*b[i],n)
                b.append((i,))
                key=min(rooted(b,v) for v in range(n+1))
                more[key]=tuple(b)
        trees=more.values()
        yield from trees


def spider(arms):
    a=[[]]
    for l in arms:
        v=0
        for _ in range(l):
            i=len(a)
            a[v].append(i)
            a.append([v])
            v=i
    return a


def metric(adj):
    n=len(adj)
    d=[[n]*n for _ in adj]
    for s in range(n):
        d[s][s]=0
        q=[s]
        for u in q:
            for v in adj[u]:
                if d[s][v]==n:
                    d[s][v]=d[s][u]+1
                    q.append(v)
        assert len(q)==n
    return d


def balls(d,k):
    return [{y for y,z in enumerate(row) if z<=k} for row in d]


def covers(d,k):
    n=len(d)
    B=balls(d,k)
    for m in range(1,n+1):
        ans=[p for p in combinations(range(n),m) if len(set.union(*(B[q] for q in p)))==n]
        if ans:
            return ans


def live(d,k,P):
    """At the static minimum all dominating multisets have distinct entries."""
    @cache
    def moves(p,q):
        return any(all(d[x][y]<=k for x,y in zip(p,r)) for r in permutations(q))
    while P:
        Q=[p for p in P if len(set().union(*(q for q in P if moves(p,q))))==len(d)]
        if len(Q)==len(P):
            return True
        P=Q
    return False


def check_tree(d,k):
    n=len(d)
    P=covers(d,k)
    m=len(P[0])
    H=len(covers(d,k//2)[0])
    B=balls(d,k)
    eq=live(d,k,P)
    packs=[q for q in combinations(range(n),m)
           if all(d[i][j]>2*k for i,j in combinations(q,2))]
    assert packs
    for q in packs:
        union=set.union(*(B[i] for i in q))
        short=all(d[x][y]<=k for i in q for x,y in combinations(B[i],2))
        assert eq==(len(union)==n and short)
    if eq:
        assert m<=H<=2*m
    if k%2==0:
        assert eq==(m==H)
    return eq


def offline(d,k,initial):
    """Exact finite automaton test of a fixed deployment against all finite words.

    Each bit set represents a possible multiset of positions after the word
    so far. Empty successor sets are losing. No domination is imposed after
    the initial position. Pruning supersets is valid by monotonicity.
    """
    n=len(d)
    posts=list(combinations_with_replacement(range(n),len(initial)))
    at=[sum(1<<j for j,p in enumerate(posts) if v in p) for v in range(n)]
    @cache
    def reach(j):
        mask=0
        for i,q in enumerate(posts):
            if any(all(d[x][y]<=k for x,y in zip(posts[j],r)) for r in permutations(q)):
                mask|=1<<i
        return mask
    pending=[1<<posts.index(tuple(sorted(initial)))]
    seen=[]
    while pending:
        mask=pending.pop()
        if any((m&mask)==m for m in seen):
            continue
        seen.append(mask)
        out=0
        while mask:
            b=mask & -mask
            out|=reach(b.bit_length()-1)
            mask-=b
        for possible in at:
            nxt=possible & out
            if not nxt:
                return False
            pending.append(nxt)
    return True


def main():
    trees=list(unlabeled(8))
    assert len(trees)==48
    for k in range(1,5):
        hits=sum(check_tree(metric(a),k) for a in trees)
        print("k",k,"trees",len(trees),"static equals online",hits)
    for k in (2,3):
        d=metric(spider([k+1]*3))
        P=covers(d,k)
        assert len(P[0])==3 and len(covers(d,k//2)[0])==4
        assert not live(d,k,P)
        assert offline(d,k,[1,k+2,2*k+3])
        print("three equal arms, k",k,"static 3, offline 3, online 4")
    for k in (2,3):
        d=metric(spider([k+1,k+1,k,k]))
        assert len(covers(d,k)[0])==3
        half=len(covers(d,k//2)[0])
        assert half>=4
        assert offline(d,k,[0,1,k+2])
        print("two short arms, k",k,"static 3, offline 3, half-radius",half)
    print("PASS")


if __name__=="__main__":
    main()
