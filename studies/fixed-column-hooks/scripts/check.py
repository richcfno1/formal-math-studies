"""Independent checks for the literal formula, the sharper shift and deletion."""
from collections import Counter,defaultdict
from functools import cache

N=72
def partitions(n,c):
    if not n: yield ()
    for p in range(min(c,n),0,-1):
        for z in partitions(n-p,p):
            yield (p,)+z

@cache
def factors(lo,hi,inv):
    f=[1]+[0]*N
    for i in range(lo,hi+1):
        if inv:
            for j in range(i,N+1): f[j]+=f[j-i]
        else:
            for j in range(N,i-1,-1): f[j]-=f[j-i]
    return f
def mult(a,b):
    f=[0]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:N+1-i]): f[i+j]+=x*y
    return f
def shift(a,d):
    return ([0]*d+a)[:N+1]
P=lambda t:factors(1,t,True)
G=lambda k:factors(k,N,True)
def formula(d,k):
    s=[0]*(N+1)
    for l in range(1,k+1):
        part=mult(mult(factors(d+1,d+l-1,False),P(l-1)),P(k-l))
        s=list(map(int.__add__,s,shift(part,d*(k-l))))
    return shift(mult(s,G(k)),d+k)

def main():
    A=Counter()
    H=Counter()
    M=defaultdict(set)
    total=0
    for n in range(25):
        for z in partitions(n,n):
            total+=1
            for i,w in enumerate(z):
                A[w,n]+=1
                for d in range(1,w):
                    a,b=z[:i],z[i+1:]
                    leg=sum(x>d for x in b)
                    k=w-d+leg
                    H[d,k,n]+=1
                    pre=a+tuple(x-1 for x in b[:leg])
                    post=b[leg:]
                    assert sum(pre)+d+sum(post)==n-k
                    assert all(y>=x for y,x in zip(pre+(d,)+post,(pre+(d,)+post)[1:]))
                    j=w-d-1
                    assert j+1+sum(x<=d+j for x in pre)==k
                    assert (pre,post) not in M[d,k,n]
                    M[d,k,n].add((pre,post))
    print(total,'partitions through size 24,',sum(H.values()),'hooks outside column 1')
    for d in range(1,16):
        a=shift(mult(factors(d,d,True),G(1)),d)
        assert a[:25]==[A[d,n] for n in range(25)]
        for k in range(1,16):
            h=formula(d,k)
            assert h[:25]==[H[d,k,n] for n in range(25)]
            for n in range(N+1):
                assert a[n]>=h[n]
                if k>=2: assert (a[n]>h[n])==(n>=d)
            dif=[a[n]-h[n+k] for n in range(N-k+1)]
            assert all(x>=0 and (x>0)==(i>=2*d+k-1) for i,x in enumerate(dif))
            if (d,k) in [(1,2),(2,5),(6,4),(13,14)]:
                print('d,k =',d,k,'first positive shifted gap at',2*d+k-1,dif[2*d+k-1:2*d+k+6])
    print('PASS 225 pairs, coefficient degrees 0 through',N)
if __name__=='__main__': main()
