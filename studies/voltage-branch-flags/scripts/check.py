"""Compare binary flag counts and ternary sphere examples with enumeration."""
from collections import Counter
from itertools import product
from functools import lru_cache


def plus(a, b):
    return frozenset(x ^ y for x in a for y in b)


def up(a, b):
    return plus(a, {0, b})


def dim(a):
    return len(a).bit_length() - 1


Z = frozenset({0})
V = frozenset(range(8))
planes = [Z, up(Z, 1), up(up(Z, 1), 2), V]


def watch(s):
    if not s:
        return [Z]
    a, u, _ = s[0]
    w = watch(s[1:])
    return [Z] + [up(l, a) for l in w] if u is None else w


def choices(slot):
    a, u, mark = slot
    x = {a} if u is None else plus({a}, u)
    return x - ({0} if mark else set())


def exhaustive(s):
    r = Counter()
    for xs in product(*map(choices, s)):
        h, path = Z, []
        for i, x in enumerate(xs):
            h = up(h, x)
            path.append(tuple(dim(plus(h, l)) for l in watch(s[i + 1:])))
        r[tuple(path)] += 1
    return r


def predicted(s):
    @lru_cache(None)
    def solve(i, b, r):
        if i == len(s):
            return Counter({(): 1})
        a, u, mark = s[i]
        w = watch(s[i + 1:])
        out = Counter()
        if u is None:
            transitions = [(r[1:], len(choices(s[i])))]
        else:
            transitions = []
            prev = 0
            for j in range(len(w) + 1):
                if j == len(w):
                    d = len(choices(s[i]))
                else:
                    t = plus(plus(b, w[j]), u)
                    d = (1 << (r[j] + dim(u) - dim(t))) if a in t else 0
                    d -= int(mark and a in u)
                assert prev <= d
                new = tuple(x + int(k < j) for k, x in enumerate(r))
                transitions.append((new, d - prev))
                prev = d
        for new, count in transitions:
            if count:
                for path, mult in solve(i + 1, up(b, a), new).items():
                    out[(new,) + path] += count * mult
        return out
    return solve(0, Z, tuple(map(dim, watch(s))))


def extremes(s):
    b, lo, hi = Z, 0, 0
    for a, u, _ in s:
        lo += int(a not in plus(b, u))
        b = up(b, a)
        hi = min(hi + 1, dim(plus(b, u)))
    return set(range(lo, hi + 1))


def checks():
    n, words, surfaces = 0, 0, 0
    for a, b, c, m in product(range(8), range(8), range(8), range(4)):
        s = [(a, planes[1], bool(m & 1)), (b, None, False),
             (c, planes[2], bool(m & 2)), (a ^ c, None, True), (0, V, False)]
        ref = exhaustive(s)
        assert predicted(s) == ref
        n += 1
        words += sum(ref.values())
        free = [(a, planes[1], False), (b, planes[2], False), (c, planes[m], False)]
        if m >= 2:
            assert {p[-1][0] for p in exhaustive(free)} == extremes(free)
        # Two initial branch voltages, final one forced by the surface relation.
        u, v = (a, planes[m], True), (b, V, False)
        valid = [(x, y) for x, y in product(choices(u), choices(v)) if x and y and x ^ y == c]
        pin = (c, None, False)
        f = predicted([u, pin])
        r = Counter()
        for (p, q), count in f.items():
            r[p[0], q[0]] += count
        if c in choices(u):
            r[dim(up(Z, c)), dim(up(Z, c))] -= 1
        assert r == Counter((dim(up(Z, x)), dim(up(up(Z, x), y))) for x, y in valid)
        surfaces += len(valid)
    print(f"{n} filtered instances, {words} words and {surfaces} prescribed puncture pairs")


def total(xs):
    s = 0
    for x in xs:
        s ^= x
    return s


def closure_steps(h, prefix, poles, weights):
    # Remove a final branch slot. All earlier pole errors lie in its room.
    if not prefix:
        return weights[0][h]
    a, u, marked = prefix[-1]
    if h[-1] != h[-2] or total(poles) not in u:
        return 0
    n = weights[len(prefix) - 1][h[:-1]]
    return n - (closure_steps(h[:-1], prefix[:-1], poles[:-1], weights) if marked else 0)


def surfaces():
    count, closed, connected = 0, 0, 0
    for a, b in product(range(8), repeat=2):
        first = [(a, planes[1], False), (3, planes[2], False)]
        branch = [(b, planes[2], True), (1, planes[2], True), (0, V, True)]
        weights = [Counter({tuple(r[0] for r in path): n for path, n in
                            predicted(first + branch[:i]).items()}) for i in range(4)]
        theory = Counter()
        for h in weights[-1]:
            theory[h] = closure_steps(h, branch, [v[0] for v in branch], weights)
            assert theory[h] >= 0
        ref = Counter()
        for xs in product(*map(choices, first + branch)):
            if total(xs[2:]):
                continue
            H, r = Z, []
            for x in xs:
                H = up(H, x)
                r.append(dim(H))
            ref[tuple(r)] += 1
            connected += int(H == V)
            closed += 1
        assert theory == ref
        count += 1
    print(f"{count} genus-one profiles, {closed} closed words, {connected} connected")


def target_checks():
    count = 0
    subspaces = {up(up(up(Z, x), y), z) for x, y, z in product(V, repeat=3)}
    for a, b, c in product(V, repeat=3):
        sets = [plus({x}, u) for x, u in zip((a, b, c), planes[:3])]
        found = {up(up(up(Z, x), y), z) for x, y, z in product(*sets)}
        for k in subspaces:
            r, ambient = 0, Z
            for s in sets:
                if not s & k:
                    r = -1
                    break
                for x in s & k:
                    ambient = up(ambient, x)
                r = min(r + 1, dim(ambient))
            assert (r == dim(k)) == (k in found)
            count += 1
    print(f"{count} exact subgroup tests")


def ternary_surfaces():
    # Independent sheet permutations over F_3^2. The root sheet carries no offset.
    points = list(product(range(3), repeat=2))
    root = (0, 0)
    nonzero = points[1:]

    def add(x, y):
        return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)

    def orbit(word, start):
        seen = {start}
        queue = [start]
        while queue:
            u = queue.pop()
            for x in word:
                y = add(u, x)
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
        return seen

    def returns(word):
        def advance(u):
            for x in word:
                u = add(u, x)
            return u

        cycles = 0
        remaining = set(points)
        while remaining:
            u = next(iter(remaining))
            while u in remaining:
                remaining.remove(u)
                u = advance(u)
            cycles += 1
        return cycles

    def rename(pair, word):
        (a, b), (c, d) = pair
        return tuple(((a*x + c*y) % 3, (b*x + d*y) % 3) for x, y in word)

    group = [m for m in product(nonzero, repeat=2) if len(set(rename(m, points))) == 9]
    for n in (3, 4):
        valid = set()
        for word in product(nonzero, repeat=n):
            if returns(word) != 9 or len(orbit(word, root)) != 9:
                continue
            euler = 9 - 9*n + returns(word) + sum(returns([x]) for x in word)
            assert euler == 18 - 6*n
            valid.add(word)
        classes = {frozenset(rename(m, word) for m in group) for word in valid}
        assert all(len(c) == 48 and c <= valid for c in classes)
        assert len(valid) == len(classes)*len(group)
        assert len(classes) == (1 if n == 3 else 9)
        print(f"Ternary sphere with {n} punctures, connected words = {len(valid)}, classes = {len(classes)}")


if __name__ == "__main__":
    checks()
    surfaces()
    target_checks()
    ternary_surfaces()
