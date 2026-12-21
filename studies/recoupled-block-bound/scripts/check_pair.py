"""Test the sampling lemma from the proof guide on finite laws, without needing closure."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import log2
from random import Random


if not __debug__:
    raise RuntimeError("Run without -O")


def cells(items, key):
    groups = defaultdict(list)
    for x in items:
        groups[key(x)].append(x)
    return groups


def couple(xs, ys, indices, mass, out):
    if not indices:
        for x, y in product(xs, ys):
            out[x, y] += mass / (len(xs) * len(ys))
        return
    i = indices[0]
    gx = cells(xs, lambda x: bool(x[i]))
    gy = cells(ys, lambda x: bool(x[i]))
    p = F(len(gx[True]), len(xs))
    q = F(len(gy[True]), len(ys))
    # The common fresh uniform draw is integrated exactly.
    for u,v,w in ((0,0,1-max(p,q)),(0,1,max(q-p,0)),
                  (1,0,max(p-q,0)),(1,1,min(p,q))):
        if w:
            couple(gx[u], gy[v], indices[1:], mass*w, out)


def test(rows):
    k = len(rows[0])
    n = len(rows)
    bits = range(k)
    mode = [max(range(1,4), key=lambda a: sum(x[i] == a for x in rows))
            for i in bits]
    J = {x:sum(1<<i for i in bits if x[i] and x[i] != mode[i]) for x in rows}
    S = {x:sum(1<<i for i in bits if x[i]) for x in rows}
    order = sorted(bits, key=lambda i:-sum(J[x]>>i & 1 for x in rows))
    assert all(sum(bool(x[i]) for x in rows)*2 <= n for i in bits)
    high = []
    prefix = 0
    for i in order:
        groups = cells(rows, lambda x: S[x] & prefix)
        var = F()
        for g in groups.values():
            a = sum(bool(x[i]) for x in g)
            var += F(4*a*(len(g)-a), n*len(g))
        if var >= F(23,25):
            high.append(i)
        prefix |= 1<<i
    base = Counter(product(rows, rows))
    iid = {p:F(w, n*n) for p,w in base.items()}

    def entropy(law, key):
        a = Counter()
        for (x,y),p in law.items():
            a[key(x,y)] += p
        return -sum(float(p)*log2(p) for p in a.values())

    def view(law, swap):
        a = Counter()
        for (x,y),p in law.items():
            if swap:
                x,y = y,x
            a[x,C[y],S[y]&C[x]] += p
        return a

    count = different = active_changes = 0
    for j in range(k+1):
        pre = sum(1<<i for i in order[:j])
        D = sum(1<<i for i in high if not pre>>i & 1)
        C = {x:pre | J[x] for x in rows}
        A = {x:(S[x]&pre,J[x]&~pre) for x in rows}
        # Independent initial groups give V with the correct probability.
        buckets = cells(product(rows,rows),
                        lambda z:(A[z[0]], A[z[1]], S[z[0]]&(C[z[0]]|C[z[1]]),
                                  S[z[1]]&(C[z[0]]|C[z[1]])))
        out = Counter()
        for (a,b,s,t),g in buckets.items():
            w = pre | a[1] | b[1]
            xs = [x for x in rows if A[x]==a and S[x]&w==s]
            ys = [x for x in rows if A[x]==b and S[x]&w==t]
            assert len(xs)*len(ys)==len(g)
            couple(xs,ys,[i for i in high if not w>>i & 1],F(len(g),n*n),out)
        assert sum(out.values())==1
        for swap in (False,True):
            assert view(iid,swap)==view(out,swap)
        H = entropy(iid,lambda x,y:(S[x]&D,A[x]))-entropy(iid,lambda x,y:A[x])
        correction = sum(((D&(C[x]|C[y])).bit_count()-
                          2*(C[y]&~C[x]).bit_count())*p for (x,y),p in iid.items())
        bound = entropy(iid,lambda x,y:(S[x]|S[y])&pre)+2*H-D.bit_count()+correction
        actual = entropy(out,lambda x,y:S[x]|S[y])
        assert bound <= actual+1e-10
        count += 1
        different += out != iid
        active_changes += out != iid and len(set(C.values())) > 1
    return count,different,active_changes


rng = Random(151)
cases = [list(product(range(2),repeat=4))]
for _ in range(40):
    n,k = 12,5
    cols = []
    for i in range(k):
        hit = rng.randrange(2,n//2+1)
        col = [0]*(n-hit)+[rng.randint(1,3) for _ in range(hit)]
        rng.shuffle(col)
        cols.append(col)
    cases.append(list(zip(*cols)))
print("cuts, changed laws, changed laws with variable active sets",
      tuple(map(sum,zip(*(test(rows) for rows in cases)))))
