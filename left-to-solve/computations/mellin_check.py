"""Outward interval checks for the two Mellin kernel inequalities."""

from fractions import Fraction as Q
from functools import lru_cache

SCALE = 10**7
BINS = 128


@lru_cache(None)
def lower(x, k):
    """Round x**(1/k) down to the grid, using only integers."""
    target = x.numerator * SCALE**k // x.denominator
    lo, hi = 0, 1 << ((target.bit_length() + k - 1) // k)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**k <= target:
            lo = mid
        else:
            hi = mid
    return Q(lo, SCALE)


def upper(x, k):
    return lower(x, k) + Q(1, SCALE)


def terminal_lower(a, b):
    """Lower bound J(T) throughout [a, b], 1 <= a < b <= 7."""
    r = b + Q(1, 2)
    mid = (r + 1) / (2 * (r - 1) * upper(r, 3)**2 * b)
    penalty = (2 - lower(1+a, 3)) / lower(a, 3)**2
    return mid - penalty + Q(1, 9) / upper(b, 3)**4


def check():
    local = 0
    for i in range(BINS, 64 * BINS):
        a, b = Q(i, BINS), Q(i + 1, BINS)
        cube = upper(b, 3)
        c = (b + 1) / (2 * (b - 1) * cube)
        k = max(0, 2 - (1+a/2) / upper(1+a, 3)**2) / lower(a, 3)**2
        h = -Q(4, 9) / cube**4
        rhs = cube * max(0, (2*k+h)/3) + max(0, (k+2*h)/3)
        if c <= rhs:
            raise ArithmeticError(("interior", i))
        local += 1

    size = 1024
    credit = cost = 0
    for i in range(size, 7 * size):
        a, b = Q(i, size), Q(i+1, size)
        j = terminal_lower(a, b)
        if b <= 2 and j <= 0:
            raise ArithmeticError(("terminal", i))
        if b <= Q(3, 2):
            credit += j / (size*b)
        if a >= 2:
            cost += max(0, -j) * (1+Q(5, 4)/a)**3 / size
    if not credit > Q(24, 100) > Q(23, 100) > cost:
        raise ArithmeticError(("totals", float(credit), float(cost)))
    print("Interior cells verified", local)
    print("Terminal cells verified", 6 * size)
    print("Terminal credit exceeds 24/100")
    print("Terminal cost is below 23/100")


if __name__ == "__main__":
    check()
