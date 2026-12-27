"""Enumerate Kunz vectors and compute width via matching, outside Lean."""
from collections import Counter
from itertools import product


def compositions(g, d):
    if d == 1:
        yield (g,)
        return
    for k in range(1, g-d+2):
        for tail in compositions(g-k, d-1):
            yield (k, *tail)


def closed(x, k):
    m = len(k)+1
    return all(x[(i+j) % m - 1] <= a + b + ((i+j)//m)
               for i, a in enumerate(x, 1) for j, b in enumerate(k, 1) if (i+j) % m)


def ideals(k):
    return [x for x in product(*(range(a+1) for a in k)) if closed(x, k)]


def middle(k):
    counts = [1]
    for a in k:
        row = [0]*(len(counts)+a)
        for i, v in enumerate(counts):
            for j in range(a+1):
                row[i+j] += v
        counts = row
    return max(counts)


def width(points):
    """Bipartite matching in the strict comparability graph."""
    graph = [[i for i, y in enumerate(points)
              if x != y and all(a <= b for a, b in zip(x, y))] for x in points]
    match = {}

    def add(i, used):
        for j in graph[i]:
            if j in used:
                continue
            used.add(j)
            if j not in match or add(match[j], used):
                match[j] = i
                return True
        return False

    return len(points) - sum(add(i, set()) for i in range(len(points)))


def main():
    checked = winners = 0
    for d in range(1, 6):
        for g in range(d, 9):
            q, r = divmod(g, d)
            canonical = (q+1,)*r + (q,)*(d-r)
            for k in compositions(g, d):
                if not closed(k, k):
                    continue
                cells = ideals(k)
                for h in range(3):
                    actual = width([(t, *x) for x in cells for t in range(h+1)])
                    best = middle((h, *canonical))
                    assert actual <= middle((h, *k)) <= best
                    expected = k == canonical or (d == 2 and h == 0 and k == canonical[::-1])
                    assert (actual == best) == expected, (k, h, actual, best)
                    checked += 1
                    winners += expected
    print("Profiles", checked, "attaining the envelope", winners)
    k = (2, 3, 3, 5)
    cells = ideals(k)
    box = Counter(map(sum, product(*(range(a+1) for a in k))))
    assert sum(k) == 13 and len(cells) == 167 and width(cells) == 25
    assert sum(min(17, size) for size in box.values()) == 166
    assert middle(k) == 43 and middle((4, 3, 3, 3)) == 50
    print("Source example", len(cells), width(cells), sorted(Counter(map(sum, cells)).items()),
          "box", middle(k), "balanced", middle((4, 3, 3, 3)))


if __name__ == "__main__":
    main()
