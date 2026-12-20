"""Independent integer checks of the column theorem and its refinements."""
from collections import defaultdict
from itertools import product


def depths(f):
    return [max(0, min(max(f[:i], default=0), max(f[i+1:], default=0)) - x)
            for i,x in enumerate(f)]


def uniform(n):
    # Summing the contributions of individual water cells independently.
    # At elevation j+1 the given column has j possible heights, and each
    # side must have a wall higher than j.
    return [sum(j*(n**i-j**i)*(n**(n-1-i)-j**(n-1-i)) for j in range(1,n))
            for i in range(n)]


def verify_uniform():
    totals = [0,0,6,228,6610,185272,5363652,164113560,5350254012]
    for n in range(1, 10):
        g = uniform(n)
        assert sum(g) == totals[n-1]
        if n <= 7:
            h = [0]*n
            for f in product(range(1,n+1),repeat=n):
                for i,x in enumerate(depths(f)):
                    h[i] += x
            assert g == h
        if n == 7:
            assert g[1:6] == [847756,1190700,1286740,1190700,847756]
        print("n =", n, g)
        N = n-1
        for k in range(1,n):
            g = [b-a for a,b in zip(g,g[1:])]
            for i,x in enumerate(g):
                expected = N-2*i-k if k%2 else -1
                assert (x>0)-(x<0) == (expected>0)-(expected<0)


def inspect(f, mass, u):
    # Every distinct rearrangement of the given multiset has weight one.
    n, N = len(f), len(f)-1
    x = mass
    assert x == x[::-1]
    possible = {sum(z >= v+d for z in f) for v in f for d in range(1,len(u))
                if u[d] > u[d-1]}
    eligible = [q for q in possible if q>=2]
    first_peak = min(N//2,n-min(eligible)) if eligible else 0
    assert [i for i,z in enumerate(x) if z==max(x)] == list(range(first_peak,n-first_peak))
    for k in range(1,n):
        x = [b-a for a,b in zip(x,x[1:])]
        for i,z in enumerate(x):
            r = min(i,N-k-i)
            if k%2 == 0:
                t = -int(any(k<=q<=N-r for q in possible))
            elif 2*i+k == N:
                t = 0
            else:
                t = (1 if 2*i+k<N else -1)*int(any(k+1<=q<=N-r for q in possible))
            assert (z>0)-(z<0) == t, (f,u,i,k,z,possible)


def verify_fixed(m):
    count = tests = 0
    rewards = [list(range(m)), [i*i for i in range(m)]] + [
        [int(i >= d) for i in range(m)] for d in range(1,m)]
    for n in range(1,9):
        groups = defaultdict(lambda:[[0]*n for u in rewards])
        for f in product(range(1,m+1),repeat=n):
            mass = groups[tuple(sorted(f))]
            v = depths(f)
            for u,row in zip(rewards,mass):
                for i,z in enumerate(v):
                    row[i] += u[z]
        count += len(groups)
        for f,mass in groups.items():
            for u,row in zip(rewards,mass):
                inspect(f,row,u)
                tests += 1
    print(count, "multisets checked across", tests, "profiles.")


if __name__ == "__main__":
    verify_uniform()
    verify_fixed(4)
