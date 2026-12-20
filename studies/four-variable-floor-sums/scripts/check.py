"""Independent check of equation (1), with repeated positions kept distinct."""
from itertools import product

def predicted(m, A):
    q, r = divmod(m, 3)
    if m <= 2:
        return 0 in A or m in A
    def side(A):
        return (min(A) >= q and max(A) <= q+1 and
                A.count(q+1) in [(0,), (1, 2), (3, 4)][r])
    return side(A) or side(tuple(m-x for x in A))

def test(m):
    best = m**2
    count = 0
    target = -m if m%3 == 0 else -max(m-2, 0)
    for a in product(range(m), repeat=4):
        # Exactly the sixteen subsets in the journal definition.
        terms = [(sum(x for i,x in enumerate(a) if mask>>i & 1),
                  (-1)**(4-mask.bit_count())) for mask in range(16)]
        s = 0
        for k in range(m):
            s += sum(sign*((k+shift)//m) for shift,sign in terms)
            assert s >= target >= -3*(m//3)
            assert (s == target) == predicted(m, a+(k+1,)), (m,a,k,s)
            best = min(best, s)
            count += int(s == target)
    assert best == target
    if m >= 3:
        assert count == (2 if m%3 == 0 else 30)
    print(f"{m:3} {m**5:10} {best:8} {count:12}")

if __name__ == "__main__":
    print("  m     inputs  minimum   minimizers")
    for m in range(1,13):
        test(m)
