"""Exact finite comparisons, with no floating-point evaluation of any slope."""
from math import gcd, isqrt

def phi(i):
    return (i+isqrt(5*i*i))//2

def f_number(b,n):
    """Coins are generated in increasing order. Stop after b(n) consecutive successes."""
    m=b(n)
    if m<=1:
        return -1
    coins=[]
    i=n
    can=1
    x=0
    gap=-1
    while x-gap<m:
        x+=1
        if b(i)==x:
            coins.append(x)
            i+=1
        if any((can>>(x-t))&1 for t in coins):
            can|=1<<x
        else:
            gap=x
    return gap

def demo(name,b,p,first=None,N=61):
    g=[f_number(b,i) for i in range(N)]
    if first:
        assert first==g[:len(first)]
    dif=[g[i]-p*b(i) for i in range(N)]
    print(name,'order',p,'G(0..14)',g[:15])
    print('  errors n=0..'+str(N-1)+':',min(dif),max(dif))
    assert all(x<=y for x,y in zip(g,g[1:]))
    return g

def main():
    demo('phi',phi,2,[-1,-1,5,7,13,15,15,20,23,26,31,31,39,41,41])
    demo('phi^2',lambda i:phi(i)+i,3,[-1,3,16,19,42,42,42,55,58,76,79,79,110,110,110])
    demo('sqrt(2)',lambda i:isqrt(2*i*i),2)
    demo('sqrt(17)',lambda i:isqrt(17*i*i),5)
    for m,s in [(3,2),(5,2),(8,3),(11,4),(16,7)]:
        p=(m-2)//(s-1)+1
        g=demo(f'{m}/{s}',lambda i:i*m//s,p)
        failures=[i for i,x in enumerate(g[:-s]) if g[i+s]!=x+p*m]
        print('  last failed shift in sample',max(failures,default=-1))
    checked=0
    for s in range(2,9):
        for m in range(s+1,15):
            if gcd(m,s)>1:
                continue
            p=(m-2)//(s-1)+1
            g=[f_number(lambda i:i*m//s,i) for i in range(37)]
            assert all(g[i+s]==g[i]+p*m for i in range(20,37-s))
            checked+=1
    print('PASS rational finite shifts in the sample 20 <= n <= 36-s for',checked,'slopes')

if __name__=='__main__':
    main()
