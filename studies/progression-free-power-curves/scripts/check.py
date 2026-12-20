"""Direct digit evaluation, exact square roots and AP tests on the output alone."""
from math import isqrt

def point(m,x):
    d=m+1
    B=1<<d
    assert 0<=x<B**d
    digits=[(x//B**i)%B for i in range(d)]
    mask=sum(1<<i for i,r in enumerate(digits) if r>=B//2)
    color=mask+B*sum(r*r for r in digits)
    assert color<1<<(4*d)
    c=int(bin(color)[2:],3)
    assert 2*c<3**(4*d)
    w=3**(5*d)
    result=w*x+3**m*(3*c+1)
    assert w*x<result<w*(x+1)
    return result

def near(n):
    m=isqrt(max(0,n.bit_length()-1))
    w=3**(5*(m+1))
    y=point(m,n//w+1)
    assert n<y<n+2*w
    return y

def ap(values):
    a=sorted(values)
    assert len(a)==len(set(a))
    b=set(a)
    for j,y in enumerate(a):
        for i in range(j):
            assert 2*y-a[i] not in b
    return len(a)*(len(a)-1)//2

def main():
    s=[]
    for m in range(3):
        a=[point(m,i) for i in range(2**((m+1)**2))]
        s.append(f"scale {m} first {a[:5]}, last {a[-1]}")
    a=[point(m,i) for m in range(9) for i in range(min(384,2**((m+1)**2)))]
    s.append(f"Union. {len(a)} points from 9 scales, {ap(a)} pairs.")
    u={near(x) for j in range(81) for x in range(max(0,2**(j*j)-2),2**(j*j)+3)}
    s.append(f"Square boundaries through level 80. {len(u)} distinct outputs, {ap(u)} pairs.")
    N=2**2916
    out=[]
    for n in range(1,1001):
        x=N+n
        m=isqrt(x**3)
        y=near(m)
        assert x**3 < y*y < (x+1)**3
        assert (y-m)**3<=m
        out.append(y)
    assert out==sorted(out)
    s.append(f"p=3/2, N=2^2916. {len(out)} terms, {ap(out)} pairs.")
    s.append("First six outputs modulo 1000000007. "+str([y%1000000007 for y in out[:6]]))
    s.append("Bit lengths of first six corrections above the floor. "+
        str([(y-isqrt((N+n)**3)).bit_length() for n,y in enumerate(out[:6],1)]))
    s.append("PASS. No nonconstant three-term progression in any tested set.")
    print(*s,sep='\n')
if __name__=='__main__':main()
