"""Enumerate by cuts and compare with exact coefficients by inclusion-exclusion."""
from itertools import combinations
from math import comb

def bounded(n, k, q):
    if q == 0:
        return 0
    return sum((-1)**j * comb(n, j)*comb(k-1-j*q, n-1)
               for j in range(1 + min(n, (k-n)//q)))

def distributions(n, k):
    table = [[0]*(k+2) for i in range(n)]
    for cuts in combinations(range(1, k), n-1):
        parts = [b-a for a,b in zip((0,)+cuts, cuts+(k,))]
        m = max(parts)
        index = n-1-parts[::-1].index(m)
        table[index][m] += 1
    return table

def test(n, k):
    rows = distributions(n, k)
    freq = [sum(col) for col in zip(*rows)]
    assert sum(freq) == comb(k-1, n-1)
    for q in range(1, k+2):
        assert bounded(n,k,q) - bounded(n,k,q-1) == freq[q]
    for x in range(1, k+1):
        for y in range(x+1, k+1):
            for a in rows:
                for b in rows:
                    assert a[x]*b[y+1] <= a[x+1]*b[y]
    mode=freq.index(max(freq))
    assert freq[:mode+1] == sorted(freq[:mode+1])
    assert freq[mode:] == sorted(freq[mode:], reverse=True)
    return freq

if __name__ == "__main__":
    checked=0
    for k in range(1,19):
        for n in range(1,k+1):
            row=test(n,k)
            checked+=sum(row)
            if k==2*n:
                print(f"n={n}  k={k}  q=1,...,{k-n+1}  {row[1:k-n+2]}")
    print("PASS, all positive compositions through total 18, count =", checked)
