"""Independent enumeration against terminal tube synthesis with varying step caps."""
from random import Random


def move(r, p, x):
    return tuple(min(x + a, max(x - a, b)) for a, b in zip(r, p))


def route(r, p, lo, hi):
    I = range(len(r))
    l = [max(lo[j] - abs(r[i] - r[j]) for j in I) for i in I]
    u = [min(hi[j] + abs(r[i] - r[j]) for j in I) for i in I]
    if any(a > b for a, b in zip(l, u)):
        return None
    waypoints = []
    for i in sorted(I, key=r.__getitem__, reverse=True):
        if l[i] <= p[i] <= u[i]:
            continue
        z = l[i] + r[i] if p[i] < l[i] else u[i] - r[i]
        waypoints.append(z)
        p = move(r, p, z)
    assert all(l[i] <= p[i] <= u[i] for i in I)
    return waypoints


def test(rng):
    n = rng.randint(1, 6)
    r = [rng.randint(0, 5) for _ in range(n)]
    p = (0,) * n
    x = 0
    for _ in range(4):
        x = rng.randint(-6, 6)
        p = move(r, p, x)
    lo = [rng.randint(-5, 3) for _ in r]
    hi = [v + rng.randint(0, 7) for v in lo]
    caps = [(rng.randint(0, 3), rng.randint(0, 3)) for _ in range(rng.randint(0, 7))]
    states = {(x, p)}
    for down, up in caps:
        states = {(z, move(r, q, z)) for v, q in states for z in range(v - down, v + up + 1)}
    answer = any(all(a <= b <= c for a, b, c in zip(lo, q, hi)) for _, q in states)
    steps = route(r, p, lo, hi)
    if steps is not None:
        for down, up in caps:
            if not steps:
                break
            x = min(x + up, max(x - down, steps[0]))
            if x == steps[0]:
                steps.pop(0)
    assert answer == (steps == [])
    return answer


if __name__ == "__main__":
    rng = Random(32771)
    print("Reachable among 3000 sampled tube/clock instances:", sum(test(rng) for _ in range(3000)))
