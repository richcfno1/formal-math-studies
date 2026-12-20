"""Independent finite diagnostics for Shevelev's two conjectures.
No imports outside Python's standard library. All comparisons are exact.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial, prod

def index(p):
    k = 0
    for a, b in zip(p, p[1:]):
        k = 2*k + int(a < b)
    return k

def code(r,d):
    return int("1" + "0"*d + "1"*r,2)

def value(r,d,x):
    return x*prod(x-r-j for j in range(1,d+1))

def poly(r,d,x):
    m = r+d+1
    z = prod(x-j for j in range(1,r+1))
    return Q(z*(value(r,d,x)-m*factorial(d)),factorial(r)*m*factorial(d))

def hill(r,d,x):
    return x*prod(r+j-x for j in range(1,d+1))

for n in range(2,10):
    freq = Counter(map(index, permutations(range(1,n+1))))
    for m in range(1,n):
        for r in range(m):
            d=m-r-1
            a=comb(n,m)*comb(m-1,r)-comb(n-1,r)
            assert freq[code(r,d)]==poly(r,d,n)==a
    print(f"n={n}  verified {n*(n-1)//2} patterns against {factorial(n)} permutations")
for r in (3,4,5,6):
    for x in range(-1,r+7):
        m=r+3
        assert value(r,2,x)-2*m==(x-m)*(x*x-r*x+2)
    print(f"k={code(r,2):3}  r={r}  d=2  quadratic discriminant={r*r-8}")
for d,y in [(2,Q(1)),(4,Q(1)),(6,Q(3,4)),(8,Q(61,100))]:
    m=d+3
    r=2
    g=1/y-sum(1/(r+j-y) for j in range(1,d+1))
    a=hill(r,d,y)/(m*factorial(d))
    margin=1-a-max(-y*g,(3-y)*g)
    assert a<1 and margin>0
    print(f"r={r} d={d} y={y}  tangent certificate margin={margin}")
assert hill(2,10,Q(1,2))>13*factorial(10)
print("r=2 d=10  height ratio at x=1/2 =",hill(2,10,Q(1,2))/(13*factorial(10)))
for r in range(3,45):
    for d in range(2,81,2):
        t=(r+d+1)*factorial(d)
        if (r,d)==(3,2):
            assert hill(r,d,1)==hill(r,d,r-1)==t
        else:
            assert hill(r,d,1)>t and hill(r,d,r-1)>t
        assert hill(r,d,0)<t and hill(r,d,r)<t
print("All even-gap brackets passed, 3 <= r <= 44, 2 <= d <= 80.")
