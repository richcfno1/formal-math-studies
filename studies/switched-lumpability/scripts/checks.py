"""Exact arithmetic stress tests, independent of Lean."""
from fractions import Fraction as F
from itertools import product
from random import Random

rng = Random(8129)
mixes = [-1, F(-1, 2), 0, F(1, 2), 1]


def switched(flow, t):
    return [[((1+t)*v+(1-t)*flow[j][i])/(2*sum(row))
             for j, v in enumerate(row)] for i, row in enumerate(flow)]


def experiment(flow, labels):
    """Push a masked distribution forwards and return all endpoint masses."""
    mu = [sum(row)/sum(map(sum, flow)) for row in flow]
    matrices = {s: switched(flow, s) for s in mixes}
    n = len(flow)

    def word(letters, path):
        v = [z if i == letters[0] else 0 for i, z in zip(labels, mu)]
        for t, b in zip(path, letters[1:]):
            v = [sum(v[i]*col[i] for i in range(n)) if j == b else 0
                 for j, col in zip(labels, zip(*matrices[t]))]
        return sum(v)

    def ck(s, t):
        return sum(word((1, b, 1), (s, t)) -
                   word((1, b), (s,))*word((b, 1), (t,))/word((b,), ())
                   for b in (0, 1))

    def energy():
        hit = [sum(v for j, v in zip(labels, row) if j)
               for row in matrices[1]]
        ave = {b: word((b, 1), (1,))/word((b,), ()) for b in (0, 1)}
        return sum(p*(x-ave[i])**2 for p, i, x in zip(mu, labels, hit))

    return word, ck, energy()


def random_flow(n):
    w = [[F(1) for _ in range(n)] for _ in range(n)]
    for _ in range(10):
        cycle = rng.sample(range(n), rng.randint(1, n))
        z = rng.randint(1, 25)
        for i, j in zip(cycle, cycle[1:]+cycle[:1]):
            w[i][j] += z
    return w


def witness(x, y):
    p, q = [[a, -a, b, -b, 0] for a, b in (x, y)]
    f = [1, 1, 1, 1, -4]
    w = [[F(1, 5) + F(p[i]*f[j]+f[i]*q[j], 2000)
          for j in range(5)] for i in range(5)]
    assert min(map(min, w)) > 0
    return experiment(w, [0, 0, 0, 0, 1])


def test():
    for k in range(100):
        n = 3+k % 6
        labels = [0, 1] + [rng.randrange(2) for _ in range(n-2)]
        _, ck, a = experiment(random_flow(n), labels)
        assert ck(-1, 1) == a
        b = ck(1, 1)
        c = ck(1, -1)
        for s, t in product(mixes, repeat=2):
            assert 4*ck(s, t) == (1-s)*(1+t)*a + 2*(1+s*t)*b + (1+s)*(1-t)*c
        r = F(1, 2)
        assert a == ck(-r, r)/r + (r-1)/r**2*ck(r, r) + (1-r)**2/r**2*ck(0, 0)

    p, pc, pe = witness((1, 0), (0, 2))
    q, qc, qe = witness((0, 0), (1, 2))
    assert pe > 0 == qe
    words = 0
    for s in mixes:
        assert pc(s, s) == qc(s, s)
        for n in range(1, 7):
            for w in product(range(2), repeat=n):
                assert p(w, [s]*(n-1)) == q(w, [s]*(n-1))
                words += 1
    assert pc(-1, 1) != qc(-1, 1)
    # Fail each one of the benchmark probes. Include long alternating traces.
    agenda = [(0, 0), (0, F(1, 2)), (F(1, 2), F(1, 2))]
    extra = 0
    for i, (b, c) in enumerate([(-3, 9), (0, -1), (-1, 1)]):
        d = c-b*b
        f, fc, fe = witness((1, 0), (b, F(d+1, 2)))
        g, gc, ge = witness((0, 0), (0, F(d-1, 2)))
        assert fe > 0 == ge
        for j, (s, t) in enumerate(agenda):
            assert (fc(s, t) == gc(s, t)) == (i != j)
        for _ in range(30):
            path = rng.choice(agenda[:i]+agenda[i+1:])
            while len(path) < 10:
                choices = [t for s, t in agenda[:i]+agenda[i+1:] if s == path[-1]]
                if not choices:
                    break
                path += (rng.choice(choices),)
            letters = [rng.randrange(2) for _ in range(len(path)+1)]
            assert f(letters, path) == g(letters, path)
            extra += 1

    # Attack the extrapolation constants on rational meshes.
    grid = 0
    for r in map(lambda z: F(z, 8), range(1, 9)):
        for i, j in product(range(-20, 21), repeat=2):
            s, t = r*i/20, r*j/20
            assert abs(-s*t/r**2) <= 1
            if s <= t:
                assert abs(1-2*s*t/r**2-(t-s)/r) <= 1
        for k in range(9):
            pcap = r*k/8
            for i, j in product(range(21), repeat=2):
                s = -pcap+(pcap+r)*i/20
                t = -pcap+(pcap+r)*j/20
                assert abs(r*r-pcap*r-2*s*t) <= r*(r+pcap)
                if s <= t:
                    assert 0 <= s*t+pcap*r*(t-s)/(pcap+r) <= r*r
                if s >= t:
                    assert 0 <= s*t+r*(s-t) <= r*r
                grid += 1
    print("Passed 100 chains, 2500 switched pairs,", words+extra,
          "indistinguishable words and", grid+13448, "mesh points.")


if __name__ == "__main__":
    test()
