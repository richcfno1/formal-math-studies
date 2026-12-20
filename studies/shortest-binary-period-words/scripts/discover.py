"""Recover the five states by monotone relaxation of 144 exact local constraints."""
from collections import Counter
from itertools import product

def mu(w):
    return "".join("01" if z=="0" else "10" for z in w)

def expand(q, a, b):
    u,v=q
    w=mu(u+v)
    w=w[a:len(w)-b]
    r=w[:3],w[-3:]
    odd=sum(w[:i]==w[-i:] and (len(w)-i)%2==1 for i in range(1,5))
    lost=int(u[0]==v[-1] and a+b==2)
    return r,odd-lost

def summary(q):
    u,v=q
    return u[0]==v[-1],int(u[0]==u[1])+int(v[-1]==v[-2])

def main():
    bits=["".join(v) for v in product("01",repeat=3) if len(set(v))>1]
    states=list(product(bits,bits))
    edges={q:[(a,b,*expand(q,a,b)) for a,b in product([0,1],repeat=2)] for q in states}
    assert all(r in states for row in edges.values() for a,b,r,d in row)
    e=dict.fromkeys(states,0)
    for i in range(60):
        f={q:max([0]+[e[r]+2*d-1 for a,b,r,d in edges[q]]) for q in states}
        if e==f:break
        e=f
    else:raise RuntimeError("unbounded exponents")
    print("Exponent relaxation. Updates",i)
    c=dict.fromkeys(states,64)
    for i in range(60):
        k={q:max([64]+[(c[r]+96*(a+b)+1)//2 for a,b,r,d in edges[q]
                         if e[q]==e[r]+2*d-1]) for q in states}
        if k==c:break
        c=k
    else:raise RuntimeError("unbounded constants")
    print("Offset relaxation. Updates",i)
    rows=Counter((summary(q),2**e[q],c[q]) for q in states)
    print("Same ends, doubles, weight, offset, multiplicity")
    for (key,w,h),m in sorted(rows.items()):print(*key,w,h,m)
    print()
    grouped=Counter()
    for q in states:
        for a,b,r,d in edges[q]:
            u=e[r]+2*d-e[q]
            assert u<=1
            slack=2*c[q]-c[r]-96*(a+b)
            if u==1:assert slack>=0
            grouped[(2**e[q],c[q],a+b,d,2**e[r],c[r],u,slack)]+=1
    print("Transitions grouped by weight and offset. Columns are")
    print("z, c, total trim, delta, y, h, exponent difference, offset slack, multiplicity")
    for key,m in sorted(grouped.items()):print(*key,m)
    print("Edges",sum(grouped.values()),"groups",len(grouped))
    print("u<=0",sum(m for k,m in grouped.items() if k[6]<=0))
    print("u=1, slack>0",sum(m for k,m in grouped.items() if k[6]==1 and k[7]>0))
    print("u=1, slack=0",sum(m for k,m in grouped.items() if k[6]==1 and k[7]==0))

if __name__=="__main__":main()
