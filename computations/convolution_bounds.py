"""Outward-rounded tridiagonal certificates for Peng's convolution problem.

All scaled quantities are integers. No floating point, external dependencies
or untrusted input. Run with Python 3.9 or later.
"""

from math import isqrt

UNIT = 10**7
BINS = 64
CUTOFF = 128
SHORT = 2 * UNIT
LONG = 20_094_000
TAIL = LONG // 2


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def edge(lo):
    """Upper bound for UNIT*w(t) on lo/BINS < t <= (lo+1)/BINS."""
    b, hi = BINS, lo + 1
    if hi <= b:
        # D(t) is nonincreasing. Use its limit from the right at lo/b.
        d = 189 if 10*lo < b else 185 if 5*lo < b else 175 if 5*lo < 2*b else 168
        return (UNIT // 100) * d
    # D(1/t) is nondecreasing. Use a lower bound over the whole interval.
    d = 189 if lo >= 10*b else 185 if lo >= 5*b else 175 if 2*lo >= 5*b else 168
    # (1+s+s^2)/sqrt(1+s) at s=b/lo, rounded up.
    upper = 1 + isqrt((UNIT * (lo**2 + lo*b + b**2))**2 // (lo**3 * (lo+b)))
    # d/100 times s^(3/2) at s=b/hi, rounded down.
    lower = isqrt(((UNIT // 100) * d)**2 * b**3 // hi**3)
    return upper - lower


def last_pivot(diag, bounds):
    """Scaled lower bound for the final pivot. Check every pivot."""
    p = diag
    for x in bounds:
        require(x >= 0 and p > 0)
        p = diag - (x*x + p-1) // p
    require(p > 0)
    return p


def main():
    # Beyond the cutoff drop the subtracted term and bound at s=1/CUTOFF.
    k = CUTOFF
    require((UNIT * (k*k+k+1))**2 <= TAIL**2 * k**3 * (k+1))
    require(last_pivot(SHORT, [TAIL]*26) > 0)

    min_long, min_short = LONG, SHORT
    for j in range(BINS):
        bounds = [edge(i*BINS+j) for i in range(k+26)]
        p = last_pivot(LONG, bounds[:k])
        require(p >= TAIL)
        min_long = min(min_long, p)
        for start in range(k):
            p = last_pivot(SHORT, bounds[start:start+26])
            min_short = min(min_short, p)
    # A run of length 28 in a support of size 28 starts at the step a.
    special = last_pivot(SHORT, [edge(i*BINS-1) for i in range(1, 28)])
    print("Scale", UNIT)
    print("Unrestricted diagonal", LONG)
    print("Minimum final pivot after 128 edges", min_long)
    print("Required tail threshold", TAIL)
    print("Sharp diagonal", SHORT)
    print("Minimum final pivot in the 8192 short interval checks", min_short)
    print("Constant tail pivot after 26 edges", last_pivot(SHORT, [TAIL]*26))
    print("Run starting at the step, pivot after 27 edges", special)


if __name__ == "__main__":
    main()
