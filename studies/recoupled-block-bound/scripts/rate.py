"""Exact rational checks for writeup/proof-guide.md. No floating point arithmetic."""
from fractions import Fraction as F


if not __debug__:
    raise RuntimeError("Run without -O")


def log_interval(x, n=96):
    x = F(x)
    assert F(1, 8) <= x <= 8
    if x < 1:
        low, high = log_interval(1/x, n)
        return -high, -low
    # log(x) = 2 atanh((x-1)/(x+1)), 1 <= x <= 8.
    t = F(x-1, x+1)
    lower = 2 * sum(t**(2*i+1)/(2*i+1) for i in range(n))
    return lower, lower + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


ln2, ln2u = log_interval(2)
ln3, ln3u = log_interval(3)
b, c, s = map(F, ['.1887219', '.04714999', '.000061'])
assert F(3,4)*ln3/ln2u - 1 > F('.18')
assert F(3,4)*ln3u/ln2 - 1 < b
beta_lower = F(3, 4)*ln3/ln2u - 1


def B_upper(t):
    if t == 1:
        return F(2)
    return ((1+t)*log_interval(1+t)[1] +
            (1-t)*log_interval(1-t)[1])/(t*t*ln2)


# Local gap argument adapted from the companion RankGapBound note.
for j in range(4):
    left, right = F(j, 4), F(j+1, 4)
    bound = beta_lower/(1+right) - (
        B_upper(1-left/2)-8*beta_lower)/(8*(1-left))
    assert bound > F('.07')
    print("quarter", j, "lower bound in millionths", int(bound*10**6))

assert 16*F('.07')*F('.92') > 1
assert F('.30')**2 > 1-F('.92')
assert 16*ln2u < 32*F('.35')
assert 32*F('.07')*F('.92') > F(49, 24)
assert F('.0056') == F('.07')*(1-F('.92'))
assert (b-s)**2 < 4*b*c
l, u = F('.487'), F('.513')
assert b*l*u < c and l+u == 1
low, high = F('.535'), F('.536')
assert 1-l + 2*s/F('.0056') < low
assert u*24/23 < high
assert 2*b/F('.0056') < 358 and 358*F('.0056')/2 > 1
assert F('.035')*358 > 8
assert 1/(2**16*ln2) < F('.000023')
d, a, b0, R = map(F, ['.189', '.064', '.0114', '25'])
assert b < d and 2/(256*ln2) < b0
assert (d+a+R*b0/18-b0)**2 < 4*d*a*R/18
assert 16+32*R == 816
rhs = 816*s + low*(a+F('.000023')) + high*b0
assert rhs < F('.09014') < F('.0919') < c/u
print("upper bound under contrary assumption", rhs, "<", F('.09014'))
print("required lower bound", c/u, ">", F('.0919'))
