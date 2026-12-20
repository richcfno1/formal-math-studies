"""Independent integer computations via Legendre sums and long division."""
from math import factorial

def factor(b):
    a={}
    p=2
    while b>1:
        while b%p==0:
            a[p]=a.get(p,0)+1
            b//=p
        p+=1
    return a

def val(n,p):
    t=0
    while n:
        n//=p
        t+=n
    return t

def digits(n,b):
    a=[]
    while n:
        n,d=divmod(n,b)
        a.append(d)
    return a[::-1]

def data(b,k):
    ps=factor(b)
    L=max((p-1)*r for p,r in ps.items())
    n=b**k
    z=min(val(n,p)//r for p,r in ps.items())
    if n<1000:
        m=factorial(n)
        assert m%(b**z)==0 and m%(b**(z+1))!=0
    r=1
    a=[]
    for _ in range(k):
        v=(r*b-1)//L
        a.append(v)
        r=r*b-v*L
        assert 0<=v<b and 1<=r<=L
    out=digits(z,b)
    assert len(out)==k
    delta=(n-1)//L-z
    assert delta>=0
    t=len(digits(k,b))
    d=len(digits(delta,b))
    mismatch=[k-1-i for i in range(k) if a[i]!=out[i]]
    assert d<=t+1 and all(i<=t for i in mismatch)
    if max(ps.values())==1:
        p=max(ps)
        assert delta==(sum(digits(n//(p**k),p))-1)//(p-1)
    return [b,k,L,delta,d,t,len(mismatch),a[-3:],out[-3:]]

def main():
    count=tight=0
    for b in range(2,162):
        for k in range(1,81):
            row=data(b,k)
            count+=1
            tight+=row[6]==row[5]+1
    lines=[f"{count} pairs with 2<=b<=161 and 1<=k<=80, {tight} equality cases for 23.",
        "b k L delta eta digits(k) mismatches last_three_target last_three_actual"]
    for b,k in [(2,6),(10,6),(10,10),(120,119),(210,209),(2310,2307),(2310,2308),(2310,2309)]:
        lines.append(str(data(b,k)))
    row=data(2310,2309)
    assert row[3:7]==[2569,2,1,2]
    d=digits(210**2309,11)
    lines.append(f"210^2309 in base 11. Length {len(d)}, sum {sum(d)}.")
    assert sum(d)==25700
    lines.append("PASS. Exact integer tests and counterexample reproduced.")
    print(*lines,sep='\n')

if __name__=="__main__":main()
