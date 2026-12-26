"""Independent floating point stress tests. No numerical result enters the proofs."""
from math import sqrt
from random import Random


def norm2(x):
    return sum(t * t for t in x)


def diff(x, y):
    return [a - b for a, b in zip(x, y)]


def check(eigs, h, c, smooth, u, v, schedule, steps, escape=False):
    def scale(x):
        return sqrt(smooth**2 + norm2([a * b for a, b in zip(eigs, x)]))

    def potential(x):
        return sum((1 - h * l / 2) * a**2 for a, l in zip(x, eigs)) - c * scale(x)

    last = float("inf")
    for n in range(steps):
        t = schedule(n)
        assert 0 <= t <= last
        last = t
        s = scale(v)
        w = [((h * l + c * l**2 / s - 1) * b + t * a) / (1 + t)
             for a, b, l in zip(u, v, eigs)]
        before = potential(v) + t / 2 * norm2(diff(v, u))
        after = potential(w) + schedule(n + 1) / 2 * norm2(diff(w, v))
        charge = h * min(eigs) / 2 * norm2(diff(w, v)) + t / 2 * norm2(diff(w, u))
        assert after + charge <= before + 1e-10 * (1 + abs(before) + abs(after))
        if eigs[-1] == eigs[-2]:
            det = lambda a, b: a[-2] * b[-1] - a[-1] * b[-2]
            assert abs((1 + t) * det(v, w) + t * det(u, v)) < 1e-9
        u, v = v, w
        if escape:
            l = max(eigs)
            drift = c * l**2 / (smooth + l) / (1 + 2 * schedule(0))
            assert sqrt(norm2(v)) + 1e-10 >= 1 + (n + 1) * drift
    if not escape:
        assert norm2(diff(v, u)) < 1e-11
        l = max(eigs)
        target = max(0, (c * l**2 / (2 - h * l))**2 - smooth**2)
        assert abs(l**2 * norm2(v) - target) < 1e-7 * (1 + target)
        assert norm2([x for x, e in zip(v, eigs) if e < l]) < 1e-9


if __name__ == "__main__":
    rng = Random(327)
    count = 0
    for schedule in [lambda n: 0, lambda n: 0.9 + 1 / (1 + n),
                     lambda n: 5 / (1 + n // 37)]:
        for eigs in [[1, 3, 3], [0.5, 1, 1.5, 2]]:
            for c in [0.05, 0.5, 3]:
                for _ in range(4):
                    u, v = [[rng.uniform(-2, 2) for _ in eigs] for _ in range(2)]
                    check(eigs, 0.25, c, 1, u, v, schedule, 3000)
                    count += 1
        check([1, 2], 1, 1, 1, [0, 1], [0, 1], schedule, 500, escape=True)
        count += 1
    print(count, "trajectories passed")
