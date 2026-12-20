"""Independent graph recursion. No frontier words, rank function or Lean masks."""
from functools import lru_cache
from math import comb

N=14
STRIDE=N+1

def cell(a,b):
    return 1<<(STRIDE*a+b)

def triangle(n,removed):
    return sum(cell(a,b) for a in range(n) for b in range(n-a) if a+b>=removed)

def right(n,k):
    return triangle(n,1) & ~sum(cell(a,0) for a in range(1,n-k))

def extend(board,u):
    """All stops after deleting u, including the immediate stop."""
    rest=board^u
    yield rest
    children=((u<<1)|(u<<STRIDE)) & rest
    allowed=children & ~((rest<<1)|(rest<<STRIDE))
    while allowed:
        v=allowed&-allowed
        yield from extend(rest,v)
        allowed-=v

def options(board):
    sources=board & ~((board<<1)|(board<<STRIDE))
    while sources:
        u=sources&-sources
        yield from extend(board,u)
        sources-=u

# A missing cell immediately above two neighboring base cells separates them.
# Every retained cell covers a contiguous interval of retained base cells.
bridges=[sum(cell(a,n-2-a) for a in range(n-1)) for n in range(N+1)]

def value(n,board):
    if not board:
        return 0
    missing=bridges[n]&~board
    if missing:
        index=(missing&-missing).bit_length()-1
        l=index//STRIDE+1
        r=n-l
        low=board & ((1<<(STRIDE*l))-1)
        # Separate components have independent moves. Translate each to its apex.
        return value(l,low>>r)^value(r,board>>(STRIDE*l))
    return connected(n,board)

@lru_cache(None)
def connected(n,board):
    g={value(n,b) for b in options(board)}
    return next(i for i in range(len(g)+1) if i not in g)

@lru_cache(None)
def raw(board):
    g={raw(b) for b in options(board)}
    return next(i for i in range(len(g)+1) if i not in g)

def main():
    # Check the splitting optimization even on arbitrary intermediate positions.
    for n in range(1,9):
        top=triangle(n,0)
        seen={top}
        todo=[top]
        while todo:
            b=todo.pop()
            assert raw(b)==value(n,b)
            for c in options(b):
                if c not in seen:
                    seen.add(c)
                    todo.append(c)
        assert len(seen)==comb(2*n+2,n+1)//(n+2)
        print("unsplit graph recursion agrees",n,len(seen))
    print("T columns give the number j of deleted top rows, starting at 0.")
    print("M columns give k starting at 0 in M_n(n-1,k).")
    for n in range(1,N+1):
        row=[value(n,triangle(n,j)) for j in range(n+1)]
        print("T",n,row,flush=True)
        if n<14:
            assert row==[((n-j)%2 if n%2 else 2*((n-j)//2)) for j in range(n+1)]
        if n%2==0 and n>2:
            rightrow=[value(n,right(n,k)) for k in range(n)]
            print("M",n,rightrow,flush=True)
            if n<14:
                assert rightrow==[k^1 for k in range(n)]
    assert right(14,13)==triangle(14,1)
    assert row[:3]==[13,10,10] and rightrow[-1]==10
    for j in (1,2):
        targets=sorted(set(value(14,b) for b in options(triangle(14,j))))
        assert all(g in targets for g in range(10)) and 10 not in targets
        print("option values, j =",j,targets)
    print("connected positions",connected.cache_info().currsize)
    print("PASS. All finite checks completed independently of the certificate.")

if __name__=="__main__":
    main()
