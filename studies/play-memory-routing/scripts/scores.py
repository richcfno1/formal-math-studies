"""Exact scaled-integer optimization over complete histories on two grids."""
from random import Random


def optimize(scale, r, limits, caps, g, c):
    states = {(0, (0,) * len(r), 0)}
    for down, up in caps:
        states = {
            (z, tuple(max(z - a * scale, min(z + a * scale, b))
                      for a, b in zip(r, p)), tv + abs(z - x))
            for x, p, tv in states
            for z in range(max(-3 * scale, x - down * scale),
                           min(3 * scale, x + up * scale) + 1)
        }
    return max((sum(a * b for a, b in zip(g, p)) - c * tv
                for _, p, tv in states
                if all(lo * scale <= v <= hi * scale
                       for (lo, hi), v in zip(limits, p))), default=None)


if __name__ == "__main__":
    rng = Random(52391)
    count = 0
    for _ in range(1000):
        radii = [rng.randint(0, 3) for _ in range(4)]
        weights = [rng.randint(-5, 5) for _ in radii]
        price = rng.randint(-3, 3)
        targets = [(rng.randint(-3, 1), rng.randint(1, 3)) for _ in radii]
        slots = [(rng.randint(0, 4), rng.randint(0, 4)) for _ in range(4)]
        instance = radii, targets, slots, weights, price
        value = optimize(1, *instance)
        assert optimize(2, *instance) == (None if value is None else 2 * value)
        count += value is not None
    print("Integer and half-grid optima agree on 1000 instances, feasible", count)
