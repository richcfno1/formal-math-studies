"""Check the exceptional lists by direct packing and construct mixed chains.

Examples use four capacities A,B,C,D. A and B form the first color.
A symbol such as C1 in layer t uses t-1 edges in C and one in D.
"""
from math import comb


def cap_lists(total):
    for a in range(total // 4 + 1):
        for b in range(a, (total - a) // 3 + 1):
            for c in range(b, (total - a - b) // 2 + 1):
                yield a, b, c, total - a - b - c


def check_layout(cap, moves):
    # Distinguish all edges. The leaf identifier is the ordered pair (bin, serial).
    used = [0] * 4
    seen, previous = set(), [[], []]
    for layer, (i, r) in enumerate(moves, 1):
        curr = []
        for j, count in [(i, layer - r), (i ^ 1, r)]:
            curr.append([(j, e) for e in range(used[j], used[j]+count)])
            used[j] += count
            assert used[j] <= cap[j]
        leaves = set(curr[0]+curr[1])
        assert len(leaves) == layer and not seen.intersection(leaves)
        assert len({j//2 for j, e in leaves}) == 1
        # Map each previous center to its current partner and leaves in order.
        assert all(len(previous[j]) <= len(curr[j]) for j in (0, 1))
        seen.update(leaves)
        previous = curr


def repair(cap, k, layer=1, last=0):
    if layer > k:
        return []
    for major in range(4):
        minor = major ^ 1
        for r in (last, last+1):
            if 2*r > layer or cap[minor] < r or cap[major] < layer-r:
                continue
            nxt = list(cap)
            nxt[major] -= layer-r
            nxt[minor] -= r
            tail = repair(nxt, k, layer+1, r)
            if tail is not None:
                return [(major, r)] + tail
    return None


def orientations(vals):
    for b in sorted(set(vals[:3])):
        rem = list(vals[:3])
        rem.remove(b)
        yield vals[3], b, *rem


def main():
    # Reachable exact loads under single-star assignments, up to arbitrary
    # permutations of the bins. This does not assume the descent lemma.
    loads = {(0, 0, 0, 0)}
    stable = {(1, 1, 1), (1, 2, 2), (2, 2, 2), (2, 3, 3), (3, 3, 3), (4, 4, 4)}
    total = 0
    for k in range(1, 17):
        loads = {tuple(sorted(e[:j]+(e[j]+k,)+e[j+1:])) for e in loads for j in range(4)}
        with_slack = {tuple(sorted(e[:j]+(e[j]+1,)+e[j+1:])) for e in loads for j in range(4)}
        cases = set(cap_lists(comb(k+1, 2)+1))
        total += len(cases)
        bad = sorted(cases-with_slack)
        print("k =", k, "capacities", len(cases), "exceptions", len(bad))
        if k >= 7:
            assert len(bad) == 6 and {c[:3] for c in bad} == stable
        if k >= 4:
            for vals in bad:
                for cap in orientations(vals):
                    path = repair(cap, k)
                    assert path is not None
                    check_layout(cap, path)
                    if k <= 6:
                        print(" ".join(map(str, cap)), " / ",
                              " ".join("ABCD"[i]+str(r) for i, r in path))
    print(total, "sorted capacities checked.")


if __name__ == "__main__":
    main()
