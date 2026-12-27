"""Independent numerical stress test. No certificate or proof imports these data."""

from random import Random


def branch(d, t, l):
    z = (l*t/(d+1))**(1/d) if d else 0.
    return z**(d+1)+l*t*(1-z), z


def solve(modes):
    # Locate a maximizer of the concave lower envelope by bisection.
    a = 0.
    b = 1.
    for _ in range(75):
        l = (a+b)/2
        v, z, _, _ = min((*branch(d, t, l), d, t) for d, t in modes)
        if z > 1:
            b = l
        else:
            a = l
    profile = [(*branch(d, t, l), d, t) for d, t in modes]
    v = min(p[0] for p in profile)
    active = [p[1:] for p in profile if p[0] <= v+1e-10]
    low = min(active)
    high = max(active)
    assert low[0] <= 1+1e-8 and v > 0
    if 1-l > 1e-10:
        assert low[0] <= 1 <= high[0]
        s = high[0]-1
        r = 1-low[0]
        if min(s, r) > 1e-9:
            witness(low, high, s, r, v)
    else:
        # Normalized anchor with no equilibrium traffic.
        witness(low, (0, 0, 1.), 1., 0., v)
    return v


def witness(low, high, x, y, v):
    z, d, t = low
    u, e, q = high
    n = x+y
    a = 1/(t*x**d)
    b = 1/(q*y**e)
    assert abs(t*a*x**d-1) < 1e-8 and abs(q*b*y**e-1) < 1e-8

    def cost(f):
        return a*f**(d+1)+b*(n-f)**(e+1)
    assert abs(cost(z*x)/cost(x)-v) < 1e-7
    assert min(cost(n*i/64) for i in range(65)) >= cost(z*x)-1e-8


def stress():
    rng = Random(15214)
    for _ in range(500):
        modes = [(0, 1.), (0, rng.uniform(.01, 1.))]
        modes += [(rng.randint(1, 9), 10**rng.uniform(-2, 2))
                  for _ in range(rng.randint(1, 10))]
        v = solve(modes)
        # Construct independent random parallel examples with perceived costs one.
        tests = [rng.choice(modes) for _ in range(6)]
        x = [rng.uniform(.1, 1) for _ in tests]
        u = [rng.random() for _ in tests]
        y = [t*sum(x)/sum(u) for t in u]
        def cost(z):
            return sum(m**(d+1)/(a*b**d) for (d, a), b, m in zip(tests, x, z))
        assert v*cost(x) <= cost(y)+1e-8


def calibration():
    for d in (1, 2, 4, 12):
        for a, b in ((.1, 2.), (1., 1.0001), (2., 85.)):
            l, r = d/b, d/a
            for _ in range(60):
                s = (l+r)/2
                v = branch(d, 1+a*s, 1)[0]
                if v < branch(d, 1+b*s, 1)[0]:
                    l = s
                else:
                    r = s
            for h in (.1, .95, 1.):
                def test(q):
                    return solve([(0, 1.), (0, h), (d, 1+a*q), (d, 1+b*q)])
                best = min(h, v)
                assert abs(test(s)-best) < 1e-8
                for i in range(13):
                    assert test(i*s/6) <= best+1e-8


if __name__ == "__main__":
    stress()
    calibration()
    print("Passed 500 mixed classes and 36 calibration scenarios.")
