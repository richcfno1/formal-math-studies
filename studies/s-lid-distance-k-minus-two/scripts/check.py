"""Compute least missing values and maximizers by direct subset extension."""
def run(k):
    S=set(range(1,k+1))-{k-2}
    L=[((),0)]
    a=[0]
    H=[]
    for n in range(1,111 if k>=8 else 24):
        hits={v for _,v in L}
        x=1
        while x in hits:
            x+=1
        if len(L)>180000:
            break
        t=n-1
        a.append(x)
        if n==k+2:
            assert x!=a[t]+a[t-k] and x==k+4
        if t>=k+2:
            if k==7 and t==22:
                assert x==205 and a[t]+a[t-k]==203
                assert ((6,11,16,21),203) in L and ((1,6,11,16,21),204) in L
            else:
                assert x==a[t]+a[t-k]
        P=tuple(reversed(range(t,0,2-k)))
        h=max(hits)
        assert [u for u,v in L if v==h]==[P]
        H.append(h)
        if k>=8 and t>0:
            assert H[t-1]<x
        L+=[(u+(n,),v+x) for u,v in L if all(n-i not in S for i in u)]
    return a,H
lines=["k last_index last_term previous_prefix_max"]
total=0
for k in range(7,41):
    a,H=run(k)
    if k==7:
        lines+=["# k=7 terms "+" ".join(map(str,a[1:])),"# maxima "+" ".join(map(str,H))]
    total+=len(H)
    lines.append(f"{k} {len(H)} {a[-1]} {H[-1]}")
lines.append(f"PASS {total} terms and unique maxima on preceding prefixes")
print(lines[-1])
