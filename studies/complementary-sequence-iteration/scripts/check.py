"""Test Wu's printed iteration and the adjunction using exact integers."""
from bisect import bisect_right

def finite():
    N=13
    tests=convex=0
    for mask in range(1<<N):
        b=[0]+[i for i in range(1,N+1) if (mask>>(i-1))&1]
        c=lambda x:bisect_right(b,x)-1
        for n,y in enumerate((i for i in range(1,N+1) if i not in b),1):
            t=c(y)
            e=x=n
            r=0
            gaps=[b[i]-b[i-1] for i in range(1,t+1)]
            for j in range(t+2):
                assert (x==y)==(r>=t)
                if j and gaps==sorted(gaps) and t**j<=b[t]**(j-1):
                    assert x==y
                    convex+=1
                r=y-b[max(0,t-r)]
                x=n+c(x)
                tests+=1
    print('All',1<<N,'patterns through 13:',tests,'stopping checks,',convex,'convex cases')

def endpoint(i): return (i+2)**(i+1)
def B(m):
    if m==0: return 0
    i=0
    while endpoint(i)<m: i+=1
    return endpoint(i)**3+(i+2)*m

def witness(i):
    t=endpoint(i)
    y=B(t)+1
    n=y-t
    x=n
    j=0
    trace=[x]
    while True:
        lo,hi=0,t+1
        while hi>lo+1:
            mid=(hi+lo)//2
            if B(mid)<=x: lo=mid
            else: hi=mid
        z=n+lo
        if z==x: break
        assert x<z<=y
        x=z
        j+=1
        trace.append(x)
    assert x==y and j==i+2
    if i<=3:print('i =',i,'t =',t,'steps =',j,'trace =',trace)
    if i in (4,8,15,25):print('i =',i,'input digits =',len(str(n)),'steps =',j)
finite()
for i in range(26):witness(i)
