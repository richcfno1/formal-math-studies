"""Supplementary calculation. Supply Long's pinned finite521 directory.

This file extends the public check.cell interface at run time. It does not
install, fetch or modify that package. Run in isolated mode with python -IB.
"""

from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys


def pinned_path():
    if not __debug__ or not sys.flags.isolated:
        raise SystemExit("Use python -IB without -O")
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python -IB extend.py path/to/research/finite521")
    directory = Path(sys.argv[1]).resolve(strict=True)
    manifest = (directory / "SHA256SUMS").read_bytes()
    expected = "7060e88f4064f4fa0033e96c9c4ef239abdea4e2411cf06d1cb33881ebe5204f"
    assert sha256(manifest).hexdigest() == expected
    lines = manifest.decode("ascii").splitlines()
    assert len(lines) == 21
    for line in lines:
        digest, name = line.split("  ")
        assert sha256((directory / name).read_bytes()).hexdigest() == digest, name
    return directory


ROOT = pinned_path()
sys.path.insert(0, str(ROOT))
import check, edge, replay, scalar, tables
from bounds import (S, step, L, K, bonuses, el, eu, eta, logbot, mul, phi0, roof,
                    tilted, up)


def scalars():
    """Bound a(t²)/a(t) with three separate lower functions."""
    R = scalar.S
    assert scalar.ln2 * 14 > 9*R and scalar.ln2 + 10000 < 694*R//1000
    assert 2*(10000 - 696)*R > 10000*scalar.phi + 2000*R
    conditions = [
        (900, lambda v: (2*R - 11*v, 10)),
        (620, lambda v: (6*max(0, 107*R//100 - v)**2, 100*R)),
        (800, lambda v: (154*R - 400*v, 1000)),
    ]
    counts = []
    for start, correction in conditions:
        left = start*R//1000
        assert correction(scalar.at(left)[0])[0] <= 0
        todo = [(left, R - R//2**14)]
        count = 0
        while todo:
            l, u = todo.pop()
            count += 1
            num, den = correction(scalar.at(u)[0])
            lower = scalar.at(up(u*u, R))[0]
            if lower*R*den < scalar.at(l)[1]*(scalar.phi*den + num):
                mid = (l+u)//2
                assert l < mid < u
                todo.extend([(l, mid), (mid, u)])
        counts.append(count)
    print("Scalar intervals", counts, flush=True)
    assert counts == [4299, 40887, 3489]


def constants():
    # Reduction to at most 259 columns.
    assert eu(-L//2) < S//2 and L + up(K, 3) < 3*S
    for x, cap in [(500, 200), (800, 30), (1000, 10)]:
        assert tilted(x*step)[1] < cap*step
    assert 4*260 + 1 - 599 == 2*221 and 100*221 > 36*599
    assert 299 - 260 + 1 + 9 + 1 < 51 and 5100 < 24*221
    assert mul(mul(1618*step, 760*step), logbot(521*360*step)) > logbot(599*S)+10000
    # Conservative ratio and entropy for a suffix of at most six.
    rho = 875*S//100000
    assert edge.ratio(858*step) > rho
    assert edge.binary(rho) > 50*step
    assert edge.binary(rho)+100000-edge.binary(rho//2) < 33*logbot(2*S)//1000
    # Directional rebates. The pinned output chord already includes .965.
    assert (94*965)**20 * 6 < (100*1000)**20
    t = 82*step
    for size, beta in [(2, 999), (10, 923)]:
        tangent = S+t-up(logbot(size*S)+10000, 20)
        assert mul(el(-t), tangent) >= beta*965*S//10**6


@cache
def high_entropy(q, k, m, tau, per_row):
    """Discretize above .075. Return gain per row or gain times size plus tau*b."""
    d = 0 if k == 0 else (1000*S//(k*m) if per_row else up(1000*S, k*m))
    v = q-d
    cutoff = 107*v//100
    assert 75*step < cutoff
    if per_row:
        assert k and not tau and d > 0
        factor, slope, width = 1, 3819*d//10000, step//10
    else:
        factor, slope, width = m, tau + (3819*S//(10*k) if k else 0), step
    gain = mul(slope, cutoff)
    for b in range(75*step, cutoff, width):
        rem = max(0, cutoff-b-width)
        gain = min(gain, mul(b, slope + 6*factor*rem**2//(100*v)))
    return gain


@cache
def odds(j, low, high):
    span = min(j*high, 1000 - 2*low, up(1000*j, j+2))
    rho = edge.ratio(span*step)
    f = edge.binary(rho)
    discount = up((f + 100000 - edge.binary(rho//2))*S, logbot(2*S))
    assert 0 < f and 0 < discount < S
    return f, discount


class Prices:
    """Bounds from the price grid for one box and one mesh size."""

    def __init__(self, args, mesh, slots):
        first, box, arr, tests, n, grid, error, cap, _, _, _ = args
        assert n % 1000 == 0 and 1000 % mesh == 0
        self.unit = n//1000
        self.mesh = mesh
        self.slots = slots
        self.grid = grid
        self.mark = [entry - arr[7]*(n-i)//n for i, entry in enumerate(grid)]
        self.cap = cap - error
        self.lambda_upper = roof(phi0+1, S-box[0]*step)
        self.bins = []
        self.built = {}
        prices = [(test[0], coef) for test, coef in zip(tests, arr[8:]) if coef]
        top = max(grid)

        @cache
        def endpoint(a, b):
            # All arguments are thousandths, so x² has an exact representation.
            assert 0 <= a <= b <= 1000
            t = b*step
            price = arr[0] + min(mul(arr[1], x)-roof(arr[2], mul(x, x))
                                 for x in (a*step, t))
            for order, weight in prices:
                if order > 0:
                    value = el(-order*t)
                else:
                    value = (S-t)**(-order)//S**(-order-1)
                price += mul(weight, value)
            return tilted(t)[0]*1000//box[3], el(price)

        def chords(a, b, lo, hi):
            f0, y0 = endpoint(a, b)
            f1, y1 = endpoint(lo, hi)
            return edge.chord(f0, f1, edge.HB), edge.chord(y0, y1, edge.SV)

        stop = {5: 200, 6: 500, 12: 1000}[slots]
        for lo in range(0, stop, mesh):
            hi = lo + mesh
            marked = chords(1000-hi, 1000-lo, 1000, 1000)
            ordinary = []
            for a in range(0, 1000-lo, mesh):
                b = a + mesh
                x, y = chords(a, b, a+lo, min(1000, b+hi))
                spare = top - max(grid[a*self.unit:b*self.unit+1])
                regular = (923*y//1000 if slots == 12 else 94*y//100) + spare//slots
                ordinary.append((x, regular, a*step, b*step))
            self.bins.append((hi, self.mark_only(lo, hi), marked, ordinary))

    def mark_only(self, lo, hi):
        local = self.mark[(1000-hi)*self.unit:(1000-lo)*self.unit+1]
        return max(0, self.cap - max(local))

    def all_weights(self, coeff):
        values = []
        for hi, mark, (fx, sy), rows in self.bins:
            base = mark + mul(fx, coeff) + (999*sy//1000 if self.slots == 12 else 94*sy//100)
            flat = pos = neg = 10**6*S
            for x, extra, a, b in rows:
                gain = mul(coeff, x) + extra
                flat = min(flat, gain)
                if self.slots == 12:
                    pos = min(pos, 2*gain + 7*a//10)
                    neg = min(neg, gain - 7*b//10)
                else:
                    pos = min(pos, gain + a//2)
                    neg = min(neg, gain - b//2)
            assert flat >= 0
            complement = S - hi*step
            shape = pos + 2*neg
            shape += 7*complement//10 if self.slots == 12 else flat + complement//2
            values.append(base + min(5*flat, max(4*flat, shape)))
        return values

    def best(self, slope, lo, hi):
        coeff = (9*slope - self.lambda_upper)//10
        if coeff < 0:
            return 0
        if coeff not in self.built:
            self.built[coeff] = self.all_weights(coeff)
        assert 0 <= lo < hi <= len(self.bins)*self.mesh
        return min(self.built[coeff][lo//self.mesh:up(hi, self.mesh)])


def short_tail(args, slots, residual):
    first, box, *rest = args
    last = args[9]
    q = S - box[1]*step
    goal = up(residual, slots)
    cap = 75*step

    def middle(b):
        return b*(2*q-11*b)//(10*S)

    if min(middle(cap), high_entropy(q, box[3], last, 0, True)) < goal:
        return None
    theta = next(t for t in range(step, cap+1, step) if middle(t) >= goal)

    def slope(b):
        penalty = up((b+up(33*5*theta, 1000))*1000, 50)
        return (381*q-181*penalty-1100*b)//1000

    if mul(theta, slope(theta)) < goal:
        return None
    small = next(x for x in range(step//10, theta+1, step//10) if mul(x, slope(x)) >= goal)
    for mesh in (10, 5, 2):
        price = Prices(args, mesh, slots)
        value = price.best(slope(small), 0, 200 if slots == 5 else 500)
        if slots*value >= last*residual:
            return 20+mesh
        if slots*value < last*residual - S//4:
            break
    return None


def prefix_budget(box, mode, last):
    lo, hi, _, h, _, y = box
    entropy = eta(lo*step) + eta(S-lo*step)
    if mode >= 2:
        c = min(check.rates[mode-2][3]*(S//100000), max(0, (lo-y)*step))
        if 0 < c < lo*step:
            entropy = min(min(2*eta(c)+eta(p-c)+eta(S-p-c), 2*eta(p)+eta(S-2*p))
                          for p in (lo*step, hi*step))
    return logbot(last*h*step) + 10000 + roof(L, hi*step) + roof(K, y*step) - entropy


def twelve(args, mode, target, mesh):
    first, box = args[:2]
    q, k = S - box[1]*step, box[3]
    assert k*first > 2000 and first >= 555
    entropy = prefix_budget(box, mode, args[9])
    theta, x, x0 = 32*step, 125*step//10, 10*step
    price = Prices(args, mesh, 12)

    def ordinary(b):
        return (2*q-11*b)//10

    def middle(b):
        return first*min(mul(u, ordinary(u)) for u in (b, 75*step))

    zs = (0, 100, 120, 140, 160, 180, 200, 230, 260, 300, 350, 400, 500)
    for z0, z1 in zip(zs, zs[1:]):
        cap = min(334, z1, 1000 - 2*z0)
        initial = [0]
        for j in range(1, 7):
            f, gamma = odds(j, z0, z1)

            def slope(b):
                deficit = up((b+roof(gamma, (j-1)*theta))*S, f)
                return (3819*q-2279*deficit-4000*b)//10000

            gain = min(first*mul(t, slope(t)) for t in (x, theta))
            gain = min(gain, price.best(slope(x), 0, cap))
            initial.append(initial[-1] + max(0, gain))
        regular = price.best(ordinary(x0), 0, cap)
        marked = price.mark_only(z0, 1000)
        heavy = price.best(ordinary(x0), z0, 1000)
        bounds = [0]*7
        for rate in (0, 500, 700, 800, 900, 950, 1000, 1050):
            tau = rate*step
            inner = min(middle(theta), high_entropy(q, k, first, tau, False))
            outer = min(middle(x0), high_entropy(q, 0, first, tau, False))
            extra = 4*min(regular, outer) + 2*max(marked, min(marked+outer, heavy))
            for r in range(7):
                total = initial[r] + (6-r)*inner + extra - roof(tau, entropy)
                bounds[r] = max(bounds[r], total)
        if min(bounds) < target:
            return False
    return True

def suffix_check(args, slots, mode):
    first, box, arr, _, _, _, _, _, need, last, _ = args
    assert 521 <= first <= last <= 575 and box[3]*last > 2000 and box[1] <= 500
    mass = up(S**3, first*(box[2]*step)**2)
    reference = el(arr[0]+sum(arr[8:]))
    credit = max(mul(S-eu(-t), reference)-roof(t, mass)
                 for t in range(100*step, 3*S+1, 100*step))
    credit = max(0, credit)  # Exact value of the dual test at zero.
    target = need*last - credit
    if target <= 0:
        return 4
    short = short_tail(args, slots, up(target, last))
    if short is not None:
        return short
    if first == 555:
        for mesh in (10, 5, 2):
            if twelve(args, mode, target, mesh):
                return 100+mesh
    return -2


def verify_cell(task):
    index, box, node, lo, hi = task
    mode, vector = node
    slots = 5 if index in (358, 732) else 6
    check.suffix = lambda *args: suffix_check(args, slots, mode)
    check.bonuses = bonuses
    if mode == 1 and lo == 555:
        coeff = vector[2]*(S//10**8)
        assert coeff >= 0

        def upgraded(p):
            for d, base in bonuses(p):
                first = max(0, d-step-up(S, 3))
                second = max(0, (box[0]-box[5])*step - up(d+step, 2))
                yield d, base + mul(coeff, mul(first, second))

        check.bonuses = upgraded
    code = check.cell(box, node, [(15, lo, hi)])
    assert code in (0, 1, 4, 22, 25, 30, 102, 105, 110), (index, box, code)
    return code


def split(box, axis, pivot):
    """Closed halves. Splits refer to p or W in thousandth units."""
    assert box[axis] < pivot < box[axis+1]
    low, high = box.copy(), box.copy()
    low[axis+1] = high[axis] = pivot
    return low, high


def choices(i, box, first):
    if i in (668, 857):
        left, right = split(box, 0, 403 if i == 668 else 414)
        low, high = split(left, 4, 175 if i == 668 else 177)
        return zip([low, high, right], [619, 685, 671] if i == 668 else [857, 824, 857])
    if i == 982:
        return zip(split(box, 0, 445), [984, 982])
    other = {461: 475, 468: 603}
    if first == 555:
        other.update({282: 590, 648: 644})
        if i == 374:
            left, right = split(box, 0, 391)
            return zip(split(left, 4, 165) + split(right, 4, 165), [369, 273, 369, 464])
        if i == 470:
            return zip(split(box, 4, 166), [470, 473])
        if i == 949:
            low, high = split(box, 4, 185)
            left, right = split(high, 0, 426)
            return zip((low,) + split(left, 4, 186) + split(right, 4, 186),
                       [913, 939, 942, 915, 941])
        if i == 1030:
            return zip(split(box, 4, 235), [1030, 1030])
    return [(box, other.get(i, i))]


def run():
    constants()
    scalars()
    tree = json.loads((ROOT / "sizes.json").read_text())
    nodes = list(replay.walk([0, 500, 70, 1000, 0, 500], tree))
    leaves = [leaf for leaf in nodes if leaf is not None]
    assert len(leaves) == 1090 and nodes.count(None) == 49
    assert check.rates[:164] == tables.a + tables.b + tables.c
    assert len(tables.used()) == 86
    for first, last, expected in [
        (521, 553, {0: 253, 1: 275, 4: 4, 30: 563}),
        (555, 575, {0: 261, 1: 259, 4: 3, 30: 461, 105: 3, 110: 117}),
    ]:
        tasks = [(i, cell, leaves[j][1], first, last)
                 for i, (box, _) in enumerate(leaves)
                 for cell, j in choices(i, box, first)]
        with ProcessPoolExecutor(max_workers=6) as pool:
            counts = Counter(pool.map(verify_cell, tasks, chunksize=4))
        print("Sizes", first, last, "cells", len(tasks), sorted(counts.items()), flush=True)
        assert counts == expected
    print("PASS extension")


if __name__ == "__main__":
    run()
