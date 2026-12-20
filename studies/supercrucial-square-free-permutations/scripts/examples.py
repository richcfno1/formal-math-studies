"""Independent, direct checks of the finite comparisons and sample permutations."""
from itertools import combinations
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
EDGE = [0,14,13,2,4,12,5,1,11,15,10,6,7,9,8,3]
LEVEL = [3,4,2,0,1,4,2,0]

if not __debug__:
    raise RuntimeError("Run without -O. Checks use assert.")


def pattern(w):
    ranks = {x:i for i,x in enumerate(sorted(w))}
    assert len(ranks) == len(w)
    return [ranks[x] for x in w]


def square(w,s,p):
    return pattern(w[s:s+p]) == pattern(w[s+p:s+2*p])


def first(w):
    for p in range(2,len(w)//2+1):
        for s in range(len(w)-2*p+1):
            if square(w,s,p):
                return s,p


def core(m):
    if m == 0:
        return []
    v = pattern(core((m+1)//4))
    return [LEVEL[i%8]*m + (v[i//4] if i%4==2 else m-1-i)
            for i in range(m)]


def family(n):
    m = n-32
    assert m>=45 and m%8==5
    return pattern(EDGE + [16+c for c in core(m)] +
                   [5*m+31-x for x in reversed(EDGE)])


def insert(w,r,c):
    a = [x + (x>=c) for x in w]
    return a[:r]+[c]+a[r:]


def check_ends():
    text = (ROOT/"lean"/"Super"/"Profile.lean").read_text("utf-8")
    assert list(map(int,re.search(r"\[([0-9,]+)\]",text).group(1).split(","))) == EDGE
    for r in range(3):
        answer = []
        for c in range(17):
            w = insert(EDGE,r,c)
            choices = [(0,2),(1,2),(0,4),(0,8)]
            answer.append(next((s,p) for s,p in choices if square(w,s,p)))
        print("Gap",r,*answer)


def compare(i,j):
    if i < 16 or j < 16:
        if i < 16 and j < 16:
            return EDGE[i] < EDGE[j]
        return i < j
    x,y = LEVEL[i%8],LEVEL[j%8]
    if x == y == 2:
        return None
    return (x,-i) < (y,-j)


def check_boundary():
    for p in (2,4,8,12,16):
        mismatches = []
        for s in range(min(16,20-p)):
            for a,b in combinations(range(p),2):
                first_cmp = compare(s+a,s+b)
                next_cmp = compare(s+p+a,s+p+b)
                if None not in (first_cmp,next_cmp) and first_cmp != next_cmp:
                    mismatches.append((a,b))
                    break
            else:
                raise AssertionError((p,s))
        print("Width",p,"witnesses",*mismatches)


if __name__ == "__main__":
    check_ends()
    check_boundary()
    for n in (77,85,93,101):
        w = family(n)
        print(n,*w)
        assert sorted(w) == list(range(n)) and first(w) is None
        for r in range(n+1):
            for c in range(n+1):
                q = insert(w,r,c)
                assert first(q) is not None
        print("All", (n+1)**2, "extensions contain a square.")
