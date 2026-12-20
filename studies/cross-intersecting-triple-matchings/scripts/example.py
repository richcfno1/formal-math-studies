"""Independent finite check of the affine witness and the normalized cases.

Only the classes with at least one triple are enumerated. See Orders.lean
for the proof covering an arbitrary number of two-block classes.
"""
from itertools import combinations, product
from math import comb
from collections import Counter

points = frozenset(product(range(3), repeat=2))
rows = tuple(frozenset((i,j) for j in range(3)) for i in range(3))
cols = tuple(frozenset((i,j) for i in range(3)) for j in range(3))
diags = tuple(tuple(frozenset((i,(s*i+j)%3) for i in range(3))
                    for j in range(3)) for s in (1,2))
affine = (rows, cols) + diags


def meets(a,b):
    return all(x & y for x in a for y in b)


def valid(f):
    return (len(f)>=2 and all(len(a)>=2 and all(len(x)==3 for x in a) and
             all(not (x & y) for x,y in combinations(a,2)) for a in f)
            and all(meets(a,b) for a,b in combinations(f,2)))


def score(f):
    assert valid(f)
    return sum(len(a)*(len(a)-1) for a in f)


def unordered(f):
    return frozenset(frozenset(a) for a in f)


def normalized(d):
    base = (rows, cols[:d])
    # All triples on the nine points meeting every fixed block.
    blocks = [frozenset(x) for x in combinations(points,3)
              if all(meets([frozenset(x)],a) for a in base)]
    extra = [a for m in range(2,d+1) for a in combinations(blocks,m)
             if all(not (x & y) for x,y in combinations(a,2))]
    totals = Counter()

    def search(f, choices):
        s = score(f)
        totals[s]+=1
        if s>20:
            assert s==24 and unordered(f)==unordered(affine)
        for i,a in enumerate(choices):
            search(f+(a,),[b for b in choices[i+1:] if meets(a,b)])

    search(base, extra)
    print(f"fixed sizes 3 and {d}, {len(blocks)} blocks, "
          f"{len(extra)} candidate classes, scores {dict(sorted(totals.items()))}")
    return totals


if __name__=="__main__":
    assert score(affine)==24>comb(6,3)
    print("Affine plane score:",score(affine))
    for k in range(2,6):
        ground=frozenset(range(2*k))
        pairs={frozenset((frozenset(a),ground-set(a))) for a in combinations(ground,k)}
        assert 2*len(pairs)==comb(2*k,k)
        if k==3:assert score(pairs)==20
    assert max(normalized(2))<=20
    assert normalized(3)[24]==1
    print("Verified the unique normalized exception.")
