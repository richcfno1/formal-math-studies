"""Independent rational checks of the proximal formulas. Run with python -B."""

from fractions import Fraction as Q
from itertools import product


def pool(rows):
    """Adjacent pooling, independent of the minimum-prefix Lean proof."""
    blocks = []
    for a, r in rows:
        blocks.append((a, r, 1))
        while len(blocks) > 1:
            b, s, m = blocks[-1]
            c, t, n = blocks[-2]
            if t * b <= s * c:
                break
            blocks[-2:] = [(b + c, s + t, m + n)]
    return [Q(r, 2 * a) for a, r, m in blocks for _ in range(m)]


def partitions(rows):
    """Enumerate all contiguous partitions with nondecreasing block averages."""
    if not rows:
        yield (), Q(0)
        return
    a = r = 0
    for i, (step, radius) in enumerate(rows, 1):
        a += step
        r += radius
        level = Q(r, 2 * a)
        for rest, value in partitions(rows[i:]):
            if not rest or level <= rest[0]:
                yield (level,) * i + rest, a * level**2 + value


def check(rows):
    t = pool(rows)
    optimum = sum(a * u**2 for (a, _), u in zip(rows, t))
    candidates = list(partitions(rows))
    assert max(v for _, v in candidates) == optimum
    assert all(z == tuple(t) for z, v in candidates if v == optimum)

    # Coordinates are stored in units of sqrt(d[j]), so all dot products
    # are rational. Quotient out coordinates where this unit vanishes.
    d, x = [], []
    history = [((), Q(0))]
    reserve = previous = Q(0)
    for (a, radius), level in zip(rows, t):
        assert previous == level or reserve == 0
        h = Q(radius) / (2 * level) if level else a
        reserve += h - a
        assert reserve >= 0
        d.append(level**2 - previous**2)
        x.append(Q(0))
        # The current gradient has coefficient one in every active coordinate.
        x = [z + 2 * h - a if w else Q(0) for w, z in zip(d, x)]
        assert min(x) >= 0 and sum(d) * (2 * h)**2 == radius**2
        history.append((tuple(x), sum(w * z for w, z in zip(d, x))))
        previous = level
    assert reserve == 0 and history[-1][1] == optimum
    for point, value in history:
        for other, target in history:
            affine = value + sum(d[j] * ((other[j] if j < len(other) else 0) - z)
                                 for j, z in enumerate(point))
            assert affine <= target

    # Reinterpret the second column as quadratic capacities.
    if rows:
        ratios = [Q(sum(r for _, r in rows[j:]), sum(a for a, _ in rows[j:]))
                  for j in range(len(rows))]
        cut = ratios.index(max(ratios))
        target = [(a, 0 if i < cut else 2 * r) for i, (a, r) in enumerate(rows)]
        gain = sum(a * u**2 for (a, _), u in zip(rows, pool(target)))
        assert gain == max(ratios) * sum(r for _, r in rows[cut:])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    choices = list(product((1, 2), (0, 1, 3)))
    count = 0
    for n in range(5):
        for schedule in product(choices, repeat=n):
            check(schedule)
            count += 1
    print(f"Verified {count} schedules with exact rational arithmetic.")
