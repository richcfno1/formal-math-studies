"""Independent search and forward check. Python 3.10+. No Lean imports."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
WORD = (
    "44344444421213313423243441244344444231442321342"
    "31341424344441343242113433221244444434134413443"
    "41323441224422443142334142443213444124342344243"
    "13142432444433241421434443122144324431312443424"
)
if not __debug__:
    raise RuntimeError("Run without -O. Checks use assert.")


def columns(cap, diagonal):
    for x in combinations_with_replacement(range(cap), 4):
        if x[diagonal] > (x[diagonal-1] if diagonal else 0):
            yield x


def signs(x, k, diagonal):
    positive, negative = set(), set()
    for i, j in combinations(range(4), 2):
        for t in range(2, k+1):
            for s in range(1, t):
                delta = t*x[i] - s*x[j] - (i == diagonal) + (j == diagonal)
                if delta > 0:
                    positive.add((i,j,t,s))
                if delta < 0:
                    negative.add((i,j,t,s))
    return positive, negative


def compatible(A, B):
    return A[0].isdisjoint(B[1]) and A[1].isdisjoint(B[0])


def search(k):
    X,Y,Z = [{x:signs(x,k,j) for x in columns(k,j)} for j in range(3)]
    pairs = [(a,b) for a in X for b in Y if compatible(X[a],Y[b])]
    triples = [(a,b,c) for a,b in pairs for c in Z
               if compatible(X[a],Z[c]) and compatible(Y[b],Z[c])]
    print(k,len(X),len(pairs),len(triples))
    return triples


def power(v, k, start, width):
    first = sorted(v[start:start+width])
    return all(sorted(v[t:t+width]) == first
               for t in range(start+width,start+k*width,width))


def check_word(w, k, M):
    points = []
    for i, row in enumerate(M):
        for t in range(1, k+1):
            counts = [t*x - (i == j) for j,x in enumerate(row)]
            points.append(counts)
    points.sort(key=sum)
    for u,v in zip([[0]*4] + points,points):
        assert all(a <= b for a,b in zip(u,v))
        section = w[::-1][sum(u):sum(v)]
        assert [section.count(c) for c in "1234"] == [b-a for a,b in zip(u,v)]
    assert sum(points[-1]) == len(w) == 188
    total = 0
    for p in range(1, len(w)//k+1):
        for i in range(len(w)-k*p+1):
            total += 1
            assert not power(w,k,i,p)
    print(total, "internal intervals")
    for row,c in zip(M,"1234"):
        widths = [p for p in range(1,(len(w)+1)//k+1)
                  if power(w+c,k,len(w)+1-k*p,p)]
        assert widths == [sum(row)]
        print(c, w.count(c), widths)
    source = (ROOT/"lean"/"Crucial"/"Witness.lean").read_text("utf8")
    raw = re.search(r"def witness : Word 4 :=\s*\[([^\]]*)\]",source).group(1)
    assert "".join(str(int(v)+1) for v in raw.split(",")) == w
    text = (ROOT/"writeup"/"main.md").read_text("utf8")
    assert "".join(re.findall(r"[1-4]{47}",text)) == w


if __name__ == "__main__":
    print("k candidates pairs triples")
    for k in range(2,9):
        T = search(k)
        if k == 7:
            assert T == [((1,2,4,4),(1,3,5,5),(1,3,6,6))]
            abc = T[0]
        else:
            assert not T
    S = [signs(x,7,j) for j,x in enumerate(abc)]
    terminal = [d for d in columns(13,3)
                if all(compatible(signs(d,7,3),s) for s in S)]
    assert terminal == [(2,6,11,12)]
    M = list(zip(*abc,terminal[0]))
    print("Rows:",M)
    check_word(WORD,7,M)
