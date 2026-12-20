"""Independent finite checks with no external dependencies. Run with python -B example.py."""
import re
from pathlib import Path
from itertools import product
from functools import lru_cache


def solutions(n):
    """Choose rows of a binary matrix from top to bottom.

    Bits in each row represent membership of vertices. Two adjacent rows
    determine which vertices still require a mark immediately below, and
    which already have one marked neighbor. If the vertex itself is
    marked, a further mark below is optional in the former case.
    """
    full=(1<<n)-1

    @lru_cache(None)
    def next_row(a,b):
        l,r=(b<<1)&full,b>>1
        if (l&r) or (a&(l|r)):
            return ()
        possible=full & ~(a|l|r)
        forced=possible & ~b
        optional=possible & b
        seq=[forced]
        c=optional
        while c:
            seq.append(c|forced)
            c=(c-1)&optional
        return seq

    @lru_cache(None)
    def rows(a,b,depth):
        if depth==1:
            return ((b,),) if 0 in next_row(a,b) else ()
        return tuple((b,*rest) for c in next_row(a,b) for rest in rows(b,c,depth-1))

    return {s for b in range(1<<n) for s in rows(0,b,n)}


def images(a):
    n=len(a)
    out=set()
    for _ in range(2):
        for g in a,a[::-1]:
            out.add(g)
            out.add(tuple(int(format(x,f"0{n}b")[::-1],2) for x in g))
        a=tuple(sum((r>>i&1)<<j for j,r in enumerate(a)) for i in range(n))
    return out


def profile(a):
    n=len(a)
    marks={(i,j) for i,r in enumerate(a) for j in range(n) if r>>j&1}
    endpoints=0
    for i,j in product(range(n),repeat=2):
        k=sum(p in marks for p in [(i+1,j),(i-1,j),(i,j-1),(i,j+1)])
        assert k==1 or (k==0 and (i,j) in marks)
        endpoints+=int((i,j) in marks and k==1)
    assert endpoints%2==0
    return (len(marks)-endpoints,endpoints//2)


def word(w):
    """Extend the word and draw all qualifying cells on two diagonal families."""
    r=len(w)
    n=4*r
    def bit(t):
        if t<0:
            return 1-w[-1-t]
        if t>=r:
            return 1-w[2*r-1-t]
        return w[t]
    def mark(x,y):
        k,i=divmod(x+y,4)
        l,j=divmod(y-x,4)
        return (i==1 and x%2==bit(k)) or (j==2 and 1-x%2==bit(l))
    return tuple(sum(int(mark(x,y))<<y for y in range(n)) for x in range(n))


def certificates(n):
    text=(Path(__file__).resolve().parent.parent/"lean"/"Reading.lean").read_text(encoding="utf8")
    digits=text.split(f"def masks{n} ")[1].split("]")[0]
    for u in re.findall(r"0x[0-9a-f]+",digits):
        yield tuple((int(u,16)>>(n*i))&((1<<n)-1) for i in range(n))


def main():
    for n in [2,4,8,16]:
        allsets=solutions(n)
        reps={min(images(a)) for a in allsets}
        induced={profile(a) for a in allsets}
        masks=list(certificates(n))
        assert len(masks)==len(reps)==n//2
        assert set(masks)==reps
        for a in masks:
            assert images(a)<=allsets
            for b in masks:
                if a!=b:
                    assert a[0] not in {g[0] for g in images(b)}
        print(n,"labeled",len(allsets),"orbits",len(reps),"induced types",len(induced))
    for r in range(1,9):
        family=set()
        for w in product([0,1],repeat=r):
            a=word(w)
            profile(a)
            family.add(a)
            assert tuple((a[0]>>(4*i+2))&1 for i in range(r))==w
        assert len(family)==2**r
        reps={min(images(a)) for a in family}
        print(4*r,"word grids",len(family),"orbits represented",len(reps))
    print("PASS")


if __name__=="__main__":
    main()
