"""Independent check via integer square roots and a second greedy implementation."""
from math import isqrt,gcd

def floor2(k):
    return isqrt(2*k*k)

def compatible(x,y):
    return floor2(x+y)==floor2(x)+floor2(y)

def generate(f,N):
    seq=[1]
    used={1}
    for i in range(1,N):
        x=seq[max(0,i-2)]
        y=1
        while y in used or not f(x,y): y+=1
        seq.append(y)
        used.add(y)
    return seq

def run():
    a=generate(compatible,4096)
    b=generate(lambda x,y:gcd(x,y)==1,4096)
    assert a[1:18:2][::-1]+[1]+a[2:21:2]==[29,7,17,11,13,6,8,4,3,1,5,2,10,9,15,16,20,18,22,14]
    assert b[1:18:2][::-1]+[1]+b[2:19:2]==[23,14,17,10,9,11,6,5,2,1,3,4,7,8,13,12,19,15,16]
    assert [next(y for y in range(1,5) if not compatible(x,y)) for x in [1,2]]==[2,1]
    for r in [a,b]:
        assert len(r)==len(set(r))
        print("riffle",r[:21])
        print("first absent",next(i for i in range(1,len(r)+2) if i not in set(r)))
    p=q=1
    for m in range(1,241):
        A=4*m*(m+2)
        while q<A:p,q=3*p+4*q,2*p+3*q
        assert p*p+1==2*q*q and q<=7*A
        vals=[q-p*j%q for j in range(m+1)]
        assert len(set(vals))==m+1
        for j,u in enumerate(vals):
            assert 0<u<=q and compatible(m,u)
            assert floor2(q*u)-q*floor2(u)==j
    print("PASS: both printed fragments, 4096 terms each, 240 Pell grids.")

if __name__=="__main__":run()
