"""Independent exact greedy enumeration. Standard Python only."""
from itertools import product, count
from collections import defaultdict
from math import isqrt
from functools import lru_cache

N = 60000
M = 14

def positive(a,b):
    """a+b*phi > 0 using only integers."""
    c=2*a+b
    if b==0:
        return c>0
    if b>0:
        return c>=0 or c*c<5*b*b
    return c>0 and c*c>5*b*b

def minus(x,y):
    return x[0]-y[0],x[1]-y[1]

@lru_cache(None)
def power(k):
    if k==0:
        return 1,0
    if k>0:
        a,b=power(k-1)
        return b,a+b
    a,b=power(k+1)
    return b-a,a

def greedy(n):
    x=n,0
    k=0
    while not positive(*minus(power(k+1),x)):
        k+=1
    neg=''
    prev='0'
    while x!=(0,0):
        assert k>=-100
        diff=minus(x,power(k))
        if positive(-diff[0],-diff[1]):
            bit='0'
        else:
            bit='1'
            assert prev=='0'
            x=diff
        if k<0:
            neg+=bit
        prev=bit
        k-=1
    return neg

@lru_cache(None)
def luc(k):
    return (2,1)[k] if k<2 else luc(k-1)+luc(k-2)

def params(w):
    k=len(w)+int(w[-1])
    s=sum((-1)**j*power(j)[0] for j,c in enumerate(w,1) if c=='1')
    t=sum((-1)**j*power(j)[1] for j,c in enumerate(w,1) if c=='1')
    return k,2*s+t,positive(s,t)

def centers(w):
    k,A,endpoint=params(w)
    if endpoint:
        yield A
    for i in count(1):
        yield A+luc(k)*((i+isqrt(5*i*i))//2+int(k%2==0))+luc(k-1)*i

def predict(w):
    if set(w)=={'0'}:
        yield 1
    for t in centers(w):
        if t-1>N:
            break
        yield t-1
        if w[0]=='0':
            if t<=N:
                yield t
            if t+1<=N:
                yield t+1

def main():
    seq=[greedy(i).ljust(M,'0') for i in range(1,N+1)]
    seen=0
    for m in range(1,M+1):
        d=defaultdict(list)
        for i,s in enumerate(seq,1):
            d[s[:m]].append(i)
        for b in product('01',repeat=m):
            w=''.join(b)
            if '11' in w:
                assert w not in d
                continue
            assert list(predict(w))==d[w], w
            seen+=1
        print('m =',m,'  observed words =',len(d))
    print('PASS:',seen,'admissible words, 1 <= N <=',N)
    for w in ['0','1','00','01','010','0100','1001','001','0000']:
        k,A,e=params(w)
        gen=centers(w)
        print(w,'k',k,'A',A,'FGH'[0 if not e else 1 if k%2 else 2],luc(k+2),luc(k+1),[next(gen) for _ in range(7)])

if __name__=='__main__':
    main()
