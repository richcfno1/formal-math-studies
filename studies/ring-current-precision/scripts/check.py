"""Independent Markov walk and optimization checks on finite rings."""
from math import sqrt, exp, log, isclose
from random import Random


def solve(p, b):
    r = [x/(1+x) for x in b]
    a, c = 1.0, 0.0
    for x, t in zip(p, r):
        a, c = a*t, (x+c)*t
    v = [c/(1-a)]
    for x, t in zip(p, r):
        v.append(t*(x+v[-1]))
    assert isclose(v[-1], v[0])
    d = [x + v[i] - v[i+1] for i, x in enumerate(p)]
    assert min(d) > 0 and isclose(sum(d), 1)
    noise = sum((1+2*y)*z*z for y, z in zip(b, d))
    aff = sum(log(1+1/y) for y in b)
    assert isclose(noise, sum(x*(x+2*y) for x, y in zip(p, v)))
    assert isclose(aff, sum(log(1+x/y) for x, y in zip(p, v)))
    return v[:-1], noise, aff, d


def optimum(p, target):
    def root(x):
        return [2*x/(sqrt(t*t+4*x)+t) for t in p]
    lo, hi = 0, 1
    while sum(log(1+x/y) for x, y in zip(p, root(hi))) > target:
        hi *= 2
    for _ in range(90):
        k = (lo+hi)/2
        w = root(k)
        if sum(log(1+x/y) for x, y in zip(p, w)) > target:
            lo = k
        else:
            hi = k
    b = [y/(x+t-y) for x, y, t in zip(p, w[1:]+w[:1], w)]
    v, noise, a, _ = solve(p, b)
    assert isclose(a, target)
    assert all(isclose(x, y) for x, y in zip(v, w))
    return noise, w


def paths(p, b, d, noise):
    n = len(p)
    dt = min(x/(1+b[i]+b[i-1]) for i, x in enumerate(p))/2
    states = [(x, i, 0) for i, x in enumerate(p)]
    for k in range(1, 5):
        steps = []
        for mass, i, val in states:
            f, r = dt*(1+b[i])/p[i], dt*b[i-1]/p[i]
            steps.extend([(mass*f, (i+1) % n, val+d[i]),
                          (mass*r, (i-1) % n, val-d[i-1]),
                          (mass*(1-f-r), i, val)])
        states = steps
        assert isclose(sum(x*y for x, _, y in states), k*dt)
        assert isclose(sum(x*(y-k*dt)**2 for x, _, y in states), k*dt*(noise-dt))


if __name__ == "__main__":
    rng = Random(1070)
    for n in range(2, 10):
        for it in range(120):
            raw = [rng.randint(1, 40) for _ in range(n)]
            p = [x/sum(raw) for x in raw]
            b = [10**rng.uniform(-1, 1) for _ in p]
            v, noise, a, d = solve(p, b)
            best, w = optimum(p, a)
            defect = sum(2*x*(y-z)**2/(x+y) for x, y, z in zip(p, v, w))
            assert noise >= best + defect - 1e-10
            mixed, _ = optimum([(x+y)/2 for x, y in zip(p, p[1:]+p[:1])], a)
            assert mixed <= best + 1e-10
            assert mixed >= (1+2/(exp(a/n)-1))/n - 1e-10
            if it < 10:
                paths(p, b, d, noise)
    print("960 profiles and 80 path enumerations passed.")
