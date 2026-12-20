"""Exact finite calculations with the original complement, standard library only."""
from fractions import Fraction as Q
from itertools import product

B = 4096


def T(r):
    missing = sorted(set(range(B+1)) - set(r))
    assert missing[0] == 0
    a = [1]
    while a[-1] < len(missing):
        a.append(missing[a[-1]])
    return a


def witness(a, b, c):
    r = [1]
    for i in range(B):
        v = r[-1]+1+((a,b,c)[i] if i < 3 else i)
        if v > B:
            break
        r.append(v)
    return r


def rank(z, lo=False):
    r=[1]
    for i in range(1,B+1):
        g=(z.numerator*i-int(lo))//z.denominator
        if r[-1]+g+1>B:
            break
        r.append(r[-1]+g+1)
    return r


for c,d in product(range(1,11), repeat=2):
    for lo in (False, True):
        a,b = rank(Q(c,d),lo),rank(Q(d,c),not lo)
        assert T(a) == b and T(b) == a
print("200 rank and left-rank cycles checked through value",B)
for x,y,z in [(1,0,2),(0,0,2),(0,1,1)]:
    w=witness(x,y,z)
    print("W",x,y,z, w[:5], "T",T(w)[:4])
assert T(witness(1,0,2))[2]+1 != T(rank(Q(1)))[2]
assert T(witness(0,0,2))[2] != T(rank(Q(1,2)))[2]
assert T(witness(0,1,1))[2] != rank(Q(1))[2]

N=8
trials=0
for bits in product([0,1], repeat=7):
    r=[1]+[k for k,b in enumerate(bits,2) if b]+list(range(10,B+1,2))
    s=T(r)
    a,b=r[1],s[1]
    end=max(a,b)*N
    history=[]
    for m in range(end+2):
        assert len(r)>N and len(s)>N
        history.append((r[:N+1],s[:N+1]))
        r=T(s)
        s=T(r)
    assert history[-1]==history[-2]
    u,v=history[-1]
    for m,(p,q) in enumerate(history):
        for i in range(N+1):
            if m>=a*i:
                assert u[i]==p[i]
            if m>=b*i:
                assert v[i]==q[i]
    d=[u[i+1]-u[i]-1 for i in range(N)]
    e=[v[i+1]-v[i]-1 for i in range(N)]
    for i,j in product(range(N),repeat=2):
        assert (j < d[i]) == (e[j] <= i)
        assert d[i]*e[j] < (i+1)*(j+1)
    l=max([Q(d[i],i+1) for i in range(N)] + [Q(i+1,e[i]+1) for i in range(N)])
    h=min([Q(d[i]+1,i+1) for i in range(N)] + [Q(i+1,e[i]) for i in range(N) if e[i]])
    assert l<h
    z=(l+h)/2
    assert rank(z)[:N+1]==u and T(rank(z))[:N+1]==v
    trials+=1
print("Prefix and time-bound checks for",trials,"inputs, indices 0 through",N)
