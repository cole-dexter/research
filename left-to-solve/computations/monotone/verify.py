"""Exact interval arithmetic for the monotone cubic convolution inequality."""
from fractions import Fraction as Q
from functools import lru_cache
from math import floor, ceil, isqrt
from subprocess import Popen, PIPE

SCALE = 10**11
BINS = 64
S = 10**8


@lru_cache(None)
def lo(x):
    """Round the cube root down to the grid, using only integers."""
    target = x.numerator * SCALE**3 // x.denominator
    left, right = 0, 1 << ((target.bit_length() + 2) // 3)
    while right - left > 1:
        mid = (left + right) // 2
        if mid**3 <= target:
            left = mid
        else:
            right = mid
    return Q(left, SCALE)


def hi(x):
    return lo(x) + Q(1, SCALE)


def ab(l, h):
    """Upper bounds on A and B on the interval [l,h]."""
    k = max(0, 2 - (1 + l/2)/hi(1+l)**2) / lo(l)**2
    m = -Q(4, 9) / hi(h)**4
    return (2*k + m)/3, (k + 2*m)/3


def coefficients(l, h):
    A, B = ab(l, h)
    a = ceil(S * max(A/l, A/h))
    b = ceil(S * max(B/l, B/h))
    c = floor(S * (l+1) / (2 * hi(h)**2 * hi(h-1)**5))
    aa, bb = ab(h/(h-1), l/(l-1))
    numerator = ((2*l-1)/2 * lo(l) * lo(l-1)
                 - hi(h-1)**2 * max(0, aa)
                 - hi(h)**2 * max(0, bb)
                 - Q(11, 20) * h / lo(l-1))
    d = floor(S * numerator / (h * (h-1)))
    assert d > 0 and c * lo((l-1)/l)**2 >= max(0, a) + max(0, b)
    return d, a, b, c


def tail(W):
    """Lower bound for the tail when the last value is at most W/S."""
    v = min(Q(1), Q(65*W, 64*S))
    f = min(Q(1), Q(isqrt(floor(v*S*S)) + 1, S))
    return Q(6, 25) * (Q(1, 2) - 8*f/5 + 3*f**2/2 - f**4/2 + f**6/10)


def check():
    proc = Popen(['./verify'], stdin=PIPE, stdout=PIPE, text=True)
    best = Q(10)
    for i in range(BINS, 2*BINS):
        t = Q(i, BINS)
        step = floor(S * lo(t)**2 / 2048)
        print(step, file=proc.stdin)
        for j in range(1, 64):
            l = t + j
            h = l + Q(1, BINS)
            step = ceil(step * hi(l/(l-1))**2)
            print(step, *coefficients(l, h), file=proc.stdin)
        proc.stdin.flush()
        vals = list(map(int, proc.stdout.readline().split()))
        assert len(vals) == (S-1)//step + 1
        for k, p in enumerate(vals):
            W = min(S, (k+1)*step)
            margin = Q(p, S) + tail(W)/Q(S-k*step, S)**2
            best = min(best, margin)
    proc.stdin.close()
    assert proc.wait() == 0
    assert best > Q(185, 10000)
    print("Minimum exceeds 0.0185, approximately", float(best))


if __name__ == '__main__':
    check()
