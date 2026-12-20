"""Elementary cross-checks. This script is separate from the Lean proofs."""

def digits(b,n):
    out=[]
    while n:
        n,d=divmod(n,b)
        out.append(d)
    return out
def S(b,n):
    return sum(digits(b,n))
def R(b,n):
    r=0
    for i in digits(b,n):
        r=b*r+i
    return r

def additive(b,r,k,z):
    # Choose a small usable J directly. The proof gives a uniform larger choice.
    c=b*b+b+1
    J=b
    while True:
        t=r-1+2*J
        u=(b-1)*J-1-S(b,z)-c
        if c*u>=b*c+t:
            break
        J+=b
    s=(b-1)*t
    e=max(4,k,r+1)
    while pow(b,e,s)!=1:
        e+=1
    assert (1+pow(b,r+1,b-1)*(z+u+c*b))%(b-1)==0
    W=1+b**(r+1)*(z+u+c*b)+b**(r+6)*(b**r-1)
    w=W//(b-1)
    n=b*c+t-((w+b**(r+1)*b*c)*pow(b,e-r-1,t))%t
    y=(n*b*b)%c
    x=(n-b*y)//c
    assert c*x+b*y==n and 0<=x<=u and 0<=y<=c
    a=[0]*(2*e+4+2*e*(u+c))
    pos=e*(u+c)
    a[pos:pos+len(digits(b,z))]=digits(b,z)
    for i,slots,flips in [(0,u,x),(1,c,y)]:
        for j in range(slots):
            pos-=e
            a[-1-pos-i if j<flips else pos+i]=1
    assert pos==0
    # Evaluate the constructed number by packing consecutive chunks.
    def val(v):
        if len(v)<=64:
            q=0
            for d in reversed(v):
                q=q*b+d
            return q
        j=len(v)//2
        return val(v[:j])+b**j*val(v[j:])
    v=[1]+[0]*r+a+[0]+[b-1]*r
    X=val(v)
    T=X+val(v[::-1])
    assert T%b**r==0 and X%s==0
    assert (T//(b**(r+1+e*(u+c))))%(b**k)==z
    # Exact digit sum from carry propagation in ordinary addition.
    carry=total=0
    for d,f in zip(v,reversed(v)):
        carry,out=divmod(carry+d+f,b)
        total+=out
    assert total+carry==s
    if len(v)<5000:
        assert X+R(b,X)==T and S(b,T)==s
    return len(v)

def run():
    counts=[0,0,0,0]
    lengths=[]
    log=[]
    for b in range(2,13):
        for n in range(1,6001):
            x=R(b,n)
            for i,t in enumerate([n+x,n*x]):
                if n%S(b,t)==0:
                    counts[i]+=1
                    q=n//S(b,t)
                    m=S(b,t)*q
                    assert t==(m+R(b,m) if not i else m*R(b,m))
                    if i:
                        assert t%S(b,t)==0
        for M in range(2,110):
            m=len(digits(b,M-1))
            C=M*(b**m-R(b,M-1))
            for d in range(2*m+3,2*m+10):
                y=M*(b**d-1)
                t=C*(b**d-1)**2
                assert t==y*R(b,y)
                assert S(b,t)+S(b,2*C-1)==d*(b-1)+S(b,C-1)+S(b,C)
                counts[2]+=1
        if b<=5:
            for r in [2,b+2]:
                for k,z in [(0,0),(3,1),(2,b*b-1)]:
                    lengths.append(additive(b,r,k,z))
                    counts[3]+=1
    for prod,x in [(False,400068),(True,48528)]:
        r=R(10,x)
        t=x*r if prod else x+r
        assert '007' in str(t) and t%37==0 and x%S(10,t)==0
        log.append(f"{x} {'*' if prod else '+'} {r} = {t} = 37 * {t//37}, sum={S(10,t)}, multiplier={x//S(10,t)}")
    log.append("ARH and MRH inputs among 11 x 6000: %d, %d. Product expansions: %d. Carry constructions: %d."%tuple(counts))
    log.append(f"Constructed block lengths from {min(lengths)} to {max(lengths)} digits.")
    log.append("PASS")
    out="\n".join(log)+"\n"
    print(out)
if __name__=="__main__":
    run()
