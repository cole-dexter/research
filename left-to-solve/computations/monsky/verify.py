"""Optional numerical tests of the p=13 count formula for all primes below 1000.

This implements the norm enumeration with tight integer bounds. It checks
the total and parity of the counts and Monsky's N=499 example, independently
of the small box enumeration in check.py. It does not use modular polynomials.
"""

from collections import Counter
from functools import lru_cache
from math import isqrt


@lru_cache(maxsize=None)
def negative_trace(x, y):
    """Compute -Tr((x+yJ)^96) in F_13 with J^2=6 using repeated squaring."""
    a, b = 1, 0
    exponent = 96
    while exponent:
        if exponent % 2:
            a, b = (a*x + 6*b*y) % 13, (a*y + b*x) % 13
        x, y = (x*x + 6*y*y) % 13, 2*x*y % 13
        exponent //= 2
    assert (a*a - 6*b*b) % 13 == 1
    return -2*a % 13


def counts(n):
    totals = Counter()
    # Each bound follows from one square in the completed-square norm.
    cmax = isqrt(4*n // 13)
    dmax = isqrt(196*n // 91)  # |7c+2d|
    bmax = isqrt(28*n)         # |7b+2d|
    for c in range(-cmax, cmax+1):
        for d in range((-dmax-7*c+1)//2, (dmax-7*c)//2 + 1):
            for b in range((-bmax-2*d+6)//7, (bmax-2*d)//7 + 1):
                square = 4*(n - 26*c*c - 2*d*d - b*d - 13*c*d) - 7*b*b
                if square < 0:
                    continue
                root = isqrt(square)
                if root*root != square or (root-b) % 2:
                    continue
                for a in {(root-b)//2, (-root-b)//2}:
                    assert n == a*a + a*b + 2*b*b + 26*c*c + 2*d*d + b*d + 13*c*d
                    s = negative_trace((a+7*b) % 13, (7*b+2*d) % 13)
                    assert s in (3, 5, 6, 11)
                    totals[s] += 1
    assert all(x % 2 == 0 for x in totals.values())
    return tuple(totals[s] // 2 for s in (3, 5, 6, 11))


def main():
    tested = 0
    for n in range(2, 1000):
        if n == 13 or any(n % d == 0 for d in range(2, isqrt(n)+1)):
            continue
        m = counts(n)
        assert sum(m) == n+1
        if n == 2:
            assert m == (0, 2, 0, 1)
        else:
            assert all(x % 2 == 0 for x in m)
        if n == 499:
            powers = tuple(x // 2 for x in m)
            assert powers == (66, 72, 81, 31)
            print("Exponents at 499:", powers)
        tested += 1
    assert tested == 167
    print("Total and parity checks passed for", tested, "primes.")


if __name__ == "__main__":
    main()
