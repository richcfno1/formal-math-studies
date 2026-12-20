"""Independent enumeration using decimal strings and ratios after deletion."""
from collections import defaultdict
from itertools import combinations
from math import gcd


def enumerate_marks(n):
    result=defaultdict(set)
    for j in range(n):
        buckets=defaultdict(list)
        for a in range(10**(n-1),10**n):
            text=str(a)
            h=text[j]
            if h=="0":
                continue
            b=int(text[:j]+text[j+1:] or "0")
            if b:
                g=gcd(a,b)
                buckets[h,a//g,b//g].append(a)
        for (h,_,_),values in buckets.items():
            for d,a in combinations(values,2):
                result[h,a,d].add(n-1-j)
    return result


def insert(h,a,k):
    text=str(a)
    j=len(text)-1-k
    assert text[j]==h
    return int(text[:j]+h+text[j:])


def main():
    last={}
    for n in range(1,6):
        pairs=enumerate_marks(n)
        c=[0]*10
        r=[0]*10
        for (h,a,d),ks in pairs.items():
            c[int(h)] += len(ks)
            if len(ks)>1:
                r[int(h)] += len(ks)
            if n==3 and h=="1":
                print("seed",a,d,ks)
        image=set()
        for (h,a,d),ks in last.items():
            for k in ks:
                pair=(h,insert(h,a,k),insert(h,d,k))
                assert pair in pairs and {k,k+1} <= pairs[pair]
                image.add((pair,k))
        assert len(image)==sum(map(len,last.values()))
        assert sum(r)>=len(image)
        print(f"n={n} C={c[1:]} R={r[1:]} injections={len(image)}")
        last=pairs


if __name__=="__main__":
    main()
