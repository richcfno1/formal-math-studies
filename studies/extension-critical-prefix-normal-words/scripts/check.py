"""Direct finite tests for the suffix witness and the tail identities."""
from itertools import product
from math import comb

def weight(w):return w.count('1')
def normal(w):
    n=len(w)
    return all(weight(w[j:j+k])<=weight(w[:k])
               for k in range(1,n+1) for j in range(1,n-k+1))
def flip(w,i):
    return w[:i]+str(1-int(w[i]))+w[i+1:]
def suffix(w,j):
    return w[len(w)-j:]

def main():
    lines=[]
    def log(*v):
        s=' '.join(map(str,v))
        lines.append(s)
        print(s)
    log('n   pnw   ecrit   ratio')
    prev=None
    for n in range(17):
        A={w for b in product('01',repeat=n) if normal(w:=''.join(b))}
        B={w for w in A if not normal(w+'1')}
        sat={w:[k for k in range((n+1)//2)
                if weight(suffix(w,k))==weight(w[:k])==weight(w[:k+1])]
             for w in A}
        assert {w for w in A if sat[w]}==B
        assert all(not normal(flip(w,j)) for w in B for k in sat[w]
                   for j in range(n-k,n) if w[j]=='0')
        if prev:assert len(A)==2*prev[0]-prev[1]
        prev=len(A),len(B)
        log(n,len(A),len(B),f'{len(B)/len(A):.8f}')
        for L in range(n//2+1):
            bal=piv=0
            for w in A:
                bal+=L-2*weight(suffix(w,L))
                for j in range(n-L,n):
                    if flip(w,j) not in A:
                        assert w[j]=='0'
                        piv+=1
            assert piv==bal
            for t in range(L+1):
                cnt=sum(weight(suffix(w,L))>=t for w in A)
                assert cnt*2**L<=len(A)*sum(comb(L,j) for j in range(t,L+1))
    log('PASS. All finite checks succeeded.')

if __name__=='__main__':main()
