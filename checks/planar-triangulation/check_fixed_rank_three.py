"""Verify the projected simplex model using exact arithmetic in Q(sqrt(2)).

Cole Dexter and GPT 6.2 Astra, December 2026. Run with Python 3.
"""

from decimal import Decimal, getcontext
from math import comb


def sign_quadratic(a, b):
    """Sign of a+b sqrt(2) for integer a,b."""
    if b == 0:
        return (a > 0) - (a < 0)
    if a == 0 or (a > 0) == (b > 0):
        return 1 if b > 0 else -1
    # An equality can occur only when both coefficients are zero.
    larger_constant = a * a > 2 * b * b
    return 1 if (a > 0) == larger_constant else -1


def simplex(k):
    return {(i, j, ell) for ell in range(k + 1)
            for j in range(k - ell + 1) for i in range(k - ell - j + 1)}


def add_generators(points):
    return {(i+a, j+b, ell+c) for i, j, ell in points for a, b, c in
            ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))}


def profile(k, points):
    # Coordinates are x=(4i+ell sqrt(2))/4, y=(4j+ell)/4.
    # The three supporting inequalities are x>=0, y>=0 and k-x-y>=0.
    boundary = 0
    coordinates = set()
    for i, j, ell in points:
        coordinates.add((4*i, ell, 4*j+ell))
        signs = (sign_quadratic(4*i, ell), (4*j+ell > 0) - (4*j+ell < 0),
                 sign_quadratic(4*k-4*i-4*j-ell, -ell))
        assert all(s >= 0 for s in signs)
        boundary += 0 in signs
    assert len(coordinates) == len(points)
    assert {(0, 0, 0), (k, 0, 0), (0, k, 0)} <= points
    return len(points), boundary, 2*len(points)-boundary-2


def every_cardinality(k):
    base = simplex(k-1)
    shell = sorted(simplex(k)-base, key=lambda p: (p[2], p[0]))
    for n in range(len(base), len(base)+len(shell)+1):
        chosen = base | set(shell[:n-len(base)])
        growth = len(add_generators(chosen))-n
        assert 0 <= growth-comb(k+2, 2) <= 3*(k+2)


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    for k in range(1, 27):
        s = simplex(k)
        sumset = add_generators(s)
        assert sumset == simplex(k+1)
        for ell, points in ((k, s), (k+1, sumset)):
            n, boundary, tau = profile(ell, points)
            assert n == comb(ell+3, 3)
            assert boundary == 3*ell
            assert tau == 2*comb(ell+3, 3)-3*ell-2
    for k in range(1, 16):
        every_cardinality(k)
    print('Exact projected simplex and sumset checks passed at k=1,...,26.')
    print('Nested partial shells and growth bounds checked for every n=1,...,816.')
    getcontext().prec = 46
    one_sixth = Decimal(1) / 6
    target = 3 / (Decimal(2).sqrt() * Decimal(6)**(2*one_sixth))
    for k in (100, 10000, 1000000):
        n = Decimal(comb(k+3, 3))
        tau = 2*n - 3*k - 2
        tau_sum = Decimal(2*comb(k+4, 3)-3*(k+1)-2)
        ratio = (tau_sum.sqrt()-tau.sqrt())/n**one_sixth
        print(f'k={k}: normalized profile {ratio:.9f}')
    print(f'Predicted limit: {target:.9f}')


if __name__ == '__main__':
    main()
