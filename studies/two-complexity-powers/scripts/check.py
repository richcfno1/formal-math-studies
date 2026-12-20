"""Re-evaluate the four witnesses as unshared trees. Check finite ranges separately."""
from dataclasses import dataclass

@dataclass(frozen=True)
class Expr:
    n: int
    c: int

    def __add__(self, other):
        return Expr(self.n + other.n, self.c + other.c)

    def __mul__(self, other):
        return Expr(self.n * other.n, self.c + other.c)

    def __pow__(self, k):
        assert k >= 1
        return self if k == 1 else self * (self ** (k-1))

t = Expr(2, 1)
p = t + t**2
u = t + t**7
for r, s, exp in [
    (16, 0, t + t**5*(t + t**3*(t + t**3))*(t + t**2*(t + t**2*(t + t**11)))),
    (0, 10, t + t*p*(t + t**3*u)*(t + t*p*u)),
    (8, 1, t + t**2*(t + t**3*(t + t**11))),
    (2, 6, t + t**3*(t + t**5)*(t + t**2*(t + t**8))),
]:
    assert exp.n == 2*3**r*5**s
    scaled = t**(r+s-1) * exp
    assert scaled == Expr(6**r*10**s, 3*r+4*s-1)
    print(f"r={r:2}, s={s:2}:  unscaled {exp},  scaled {scaled}")

def fits(r,s,k):
    if r >= 8*k:
        return 16*k <= r + 8*s
    if r < 2*k:
        return 10*k <= s + 4*(r//2)
    z, d = divmod(r-2*k, 6)
    return 6*k <= s + 5*z + int(d >= 4 and z+2 <= k)

def envelope(r,s):
    return min((r+8*s)//16, (5*r+6*s)//46, (2*r+s)//10)

best = {}
for r in range(161):
    for s in range(161):
        best[r,s] = max([0] + [1+best[r-a,s-b] for a,b in
                               ((16,0),(0,10),(8,1),(2,6)) if a<=r and b<=s])
        e = envelope(r,s)
        assert best[r,s] == e-int(not fits(r,s,e))
        for k in range(e+2):
            assert fits(r,s,k) == (k<=best[r,s])
print("Packing optimum and feasibility verified for all 0 <= r,s <= 160")
print("Case (r,s)=(4,5):", envelope(4,5), best[4,5])
print("Case (r,s)=(8,11):", envelope(8,11), best[8,11])

N = 8192
C = {2:1}
for n in range(4,N+1,2):
    opts = [C[a] + C[n-a] for a in range(2,n//2+1,2)]
    opts.extend(C[a] + C[n//a] for a in range(2,int(n**0.5)+1,2) if n%(2*a)==0)
    C[n] = min(opts)
for n,c in C.items():
    assert n.bit_count() * n**3 <= 8**c
    if n.bit_count() > 1:
        assert 4*n <= 3*2**c
print(f"Cubic and gap estimates independently verified on all positive even inputs <= {N}")
for q in range(3,128,2):
    b = C[2*q]-1
    H = b+8**b//q**3 - 1
    if H < 13 and q*(2**(H+1)) <= N:
        print(f"Stable from H={H} for q={q} by bound; testing to {N}")
        for h in range(H,13):
            if q*(2**(h+1)) <= N:
                assert C[q*(2**(h+1))] == 1 + C[q*(2**h)]
print("All finite checks passed.")
