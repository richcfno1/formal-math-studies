"""Finite cross-checks of products, added rows and traces. Python 3.10+."""
from itertools import combinations, product


def omissions(rows, n):
    return [sum(not (x >> i & 1) for x in rows) for i in range(n)]


def closed(rows):
    return all((x | y) in rows for x in rows for y in rows)


def pad(rows, n, size, radius):
    assert size >= (radius + 2) * n
    blocks = [i % n for i in range(size)]
    lifted = {sum(((x >> i) & 1) << j for j, i in enumerate(blocks)) for x in rows}
    full = (1 << size) - 1
    result = lifted | {full ^ (1 << i) for i in range(size)}
    assert len(result) == len(rows) + size
    assert closed(result)
    old = omissions(rows, n)
    for t in range(radius + 1):
        for remove in combinations(range(size), t):
            keep = full ^ sum(1 << i for i in remove)
            projected = {x & keep for x in result}
            assert len(projected) + t == len(result)
            surviving = [j for j in range(size) if j not in remove]
            assert all((keep ^ (1 << j)) in projected for j in surviving)
            counts = [sum(not (x >> j & 1) for x in projected) for j in surviving]
            assert counts == [old[blocks[j]] + 1 for j in surviving]
            assert min(counts) == min(old) + 1
    return result


def test():
    count = 0
    regular = 0
    for n in range(1, 5):
        full = (1 << n) - 1
        for mask in range(1 << full):
            rows = {full} | {i for i in range(full) if mask >> i & 1}
            if not closed(rows):
                continue
            missing = omissions(rows, n)
            assert 2 * min(missing) <= len(rows)
            square = {x | (y << n) for x, y in product(rows, repeat=2)}
            assert len(square) == len(rows) ** 2
            assert closed(square)
            assert omissions(square, 2*n) == [len(rows) * r for r in missing] * 2
            pad(rows, n, 4*n + 1, 2)
            count += 1
            regular += len(set(missing)) == 1
    print(f"Checked {count} full-support families through four points, {regular} regular.")
    six = pad({0, 1}, 1, 4, 2)
    assert len(six) == 6 and omissions(six, 4) == [2] * 4
    # One intermediate round makes the number of omissions divisible by 2.
    first = pad(set(range(256)), 8, 16, 0)
    final = pad(first, 16, 53, 1)
    assert len(final) == 325 and omissions(final, 53) == [130] * 53
    assert 3 * len(final) == 5 * (len(final) - 130)


if __name__ == "__main__":
    test()
