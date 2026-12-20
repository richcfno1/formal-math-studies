"""Check regular cycles by sorting and subtracting actual base-five strings."""
from collections import Counter
from math import gcd


def words(n):
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-a-b+1):
                for d in range(n-a-b-c+1):
                    yield (a,b,c,d,n-a-b-c-d)


def delta(i):
    up = "".join(str(d)*h for d,h in enumerate(i))
    return int(up[::-1], 5)-int(up, 5)


def idx(n, v):
    counts = [0]*5
    for _ in range(n):
        v, d = divmod(v, 5)
        counts[d] += 1
    assert v == 0
    return tuple(counts)


def regular(i):
    return min(i)>0 and i[-1]>i[0]


def partition(i):
    s,a,b,d,v = i
    c = v-s
    assert a == d and min(a,b,c,s)>0
    while (2*a+b+c)%2 == 0:
        assert a%2 == b%2 == c%2 == 0
        a,b,c = a//2,b//2,c//2
    assert a >= 2 and b >= 2 and b%2 == 0 and c%2 == 1 and (a%2 == 0 or c<a)
    return {a,a+b,c}


def test(parts):
    r = sum(parts)
    assert len(parts)==3
    p = 1
    while True:
        if any({(s*2**p*x)%r for x in parts} == parts for s in [1,-1]):
            break
        p += 1
    q = 1
    while pow(2,q,r) not in (1,r-1):
        q += 1
    assert q%p==0
    if gcd(*parts)==1:
        assert q//p in (1,2,3)
    return p


def count(n):
    seen = set()
    by_zero = Counter()
    periods = Counter()
    for i in words(n):
        state = i
        path = []
        pos = {}
        while state not in seen:
            seen.add(state)
            path.append(state)
            pos[state] = len(pos)
            state = idx(n,delta(state))
        if state not in pos:
            continue
        cycle = path[pos[state]:]
        if not all(regular(t) for t in cycle):
            continue
        for j,t in enumerate(cycle):
            parts = partition(t)
            assert test(parts)==len(cycle)
            u = cycle[(j+1)%len(cycle)]
            assert any({(s*2*d)%sum(parts) for d in parts}==partition(u) for s in [1,-1])
            by_zero[t[0]] += 1
            if t[0]==1:
                periods[len(cycle)] += 1
        assert len({delta(t) for t in cycle})==len(cycle)
    for s in range(1,n//2+1):
        r = n-2*s
        while r>0 and r%2==0:
            r //= 2
        assert by_zero[s] == max(0,r-3)**2//12
    print(n, len(seen), sum(by_zero.values()), by_zero[1], dict(sorted(periods.items())))
    return len(seen)


if __name__ == "__main__":
    print("digits  all indices  regular  primitive  primitive members by length")
    total = sum(count(n) for n in range(2,36))
    print("Total indices:", total)
    for i in [(1,2,2,2,16),(1,2,12,2,6),(1,2,6,2,12)]:
        print("Index", i, "parts", sorted(partition(i)), "period", test(partition(i)))
