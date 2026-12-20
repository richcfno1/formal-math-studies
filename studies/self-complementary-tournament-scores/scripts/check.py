"""Direct counts, without any dependency on Lean or the proof decompositions."""
from itertools import combinations, combinations_with_replacement
from math import comb

def scores(n):
    m=n//2
    weak=strong=0
    for x in combinations_with_replacement(range((n-1)//2+1),m):
        s=x+((m,) if n%2 else ())+tuple(n-1-t for t in reversed(x))
        assert len(s)==n and sum(s)==comb(n,2)
        if n>1:
            slack=min(sum(s[:i])-comb(i,2) for i in range(1,n))
        else:
            slack=1
        weak+=slack>=0
        strong+=slack>0
    return weak,strong

def brute(n):
    pairs=list(combinations(range(n),2))
    allseq=set()
    strongseq=set()
    for code in range(1<<len(pairs)):
        outs=[set() for _ in range(n)]
        for k,(i,j) in enumerate(pairs):
            if code>>k & 1:
                i,j=j,i
            outs[i].add(j)
        s=tuple(sorted(map(len,outs)))
        if not all(s[i]+s[-1-i]==n-1 for i in range(n)):
            continue
        allseq.add(s)
        for i in range(n):
            reach={i}
            for _ in range(n):
                reach=reach.union(*(outs[j] for j in reach))
            if len(reach)!=n:
                break
        else:
            strongseq.add(s)
    return len(allseq),len(strongseq)

def bridge(m):
    good=low=first=pos=0
    for y in combinations(range(2*m),m):
        h=a=0
        returns=[]
        for i in range(2*m):
            if i in y:
                a+=h
                h-=1
            else:
                h+=1
            if h==0:
                returns.append((i+1,a))
        good+=all(t>=0 for _,t in returns)
        low+=m==0 or all(a<t for _,t in [(0,0)]+returns[:-1])
        if m:
            first+=returns[0][0]
            if a>=0:
                pos+=returns[0][0]
    return good,low,first,pos

def main():
    print("n SCS SSCS")
    table=[scores(n) for n in range(20)]
    for n,row in enumerate(table):
        if n<=6:
            assert row==brute(n)
        if n>=4:
            assert all((2**n)**4 <= 2**28*n**3*c**4 and n**3*c**4 <= 2**28*(2**n)**4 for c in row)
        print(n,*row)
    rows=[bridge(i) for i in range(10)]
    print("m A L K K+")
    for m,row in enumerate(rows):
        print(m,*row)
        a,l,k,p=row
        assert a==table[2*m+1][0]
        assert sum(rows[i][1]*rows[m-i][0] for i in range(m+1))==comb(2*m,m)
        assert k==(4**m if m else 0)
        assert p<=k<=2*p
        assert sum(rows[i][0]*rows[m-i][3] for i in range(m+1))==2*m*a
    print("PASS. Tournaments 0..6, score lists 0..19 and bridge identities 0..9.")
if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
