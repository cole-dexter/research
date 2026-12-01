"""Exact uniform local radii for the sharp four-qutrit Werner curve."""

from fractions import Fraction as F
from math import comb


def relative_distance_squared(delta):
    return 2 * delta**2 * (1 - delta**2 / 4) / (1 - delta**2 / 2)**2


def ratio_bound(delta):
    distance_squared = relative_distance_squared(delta)
    lo, hi = 0, 30000
    while hi - lo > 1:
        mid = (lo + hi) // 2
        bound = F(mid, 100000)
        if (bound / (1 + bound))**2 >= distance_squared:
            hi = mid
        else:
            lo = mid
    result = F(hi, 100000)
    if (result / (1 + result))**2 < distance_squared:
        raise ValueError(delta)
    return result


def positive_margin(t, u, before_ppt):
    """Lower bound for gap / y^2, dividing by t on the first interval."""
    if t == 0:
        return 2 - (6 + F(7, 9)) * u - F(7, 4) * u**2
    minimum = (1 - 3 * t)**4 if before_ppt else 1 - 3 * t
    g = (1 - 2 * t) * (1 - t)**3
    h = 2 * t * (1 - t)**2 * (1 - 2 * t)
    r = 2 * t * (1 - t)**3
    margin = h - ((1 - minimum) / 2 + F(7, 18) * r) * u - (g - minimum) * u**2 / 4
    return margin / t if before_ppt else margin


def bernstein_coefficients(function, lo, hi, degree):
    """Interpolate in Newton form and convert to Bernstein coefficients on [lo,hi]."""
    values = [function(lo + (hi - lo) * F(i, degree)) for i in range(degree + 1)]
    polynomial = [F(0)] * (degree + 1)
    basis = [F(1)]
    for j in range(degree + 1):
        for k, coefficient in enumerate(basis):
            polynomial[k] += values[0] * coefficient
        values = [b - a for a, b in zip(values, values[1:])]
        # Update binomial(degree*x,j) by multiplying by (degree*x-j)/(j+1).
        extended = [F(0)] * (len(basis) + 1)
        for k, coefficient in enumerate(basis):
            extended[k] -= F(j, j + 1) * coefficient
            extended[k + 1] += F(degree, j + 1) * coefficient
        basis = extended
    return [
        sum(polynomial[k] * F(comb(i, k), comb(degree, k)) for k in range(i + 1))
        for i in range(degree + 1)
    ]


def main():
    rows = [(F(1, 3), F(1, 10)), (F(17, 50), F(19, 200)),
            (F(2, 5), F(11, 200)), (F(9, 20), F(1, 40)),
            (F(23, 50), F(39, 2000)), (F(47, 100), F(7, 500)),
            (F(12, 25), F(9, 1000)), (F(49, 100), F(9, 2000)),
            (F(99, 200), F(11, 5000))]
    for endpoint, delta in rows:
        u = ratio_bound(delta)
        first = bernstein_coefficients(lambda t: positive_margin(t, u, True), F(0), F(1, 3), 3)
        second = (bernstein_coefficients(lambda t: positive_margin(t, u, False), F(1, 3), endpoint, 4)
                  if endpoint > F(1, 3) else [])
        if min(first + second) <= 0:
            raise ArithmeticError((endpoint, delta, first, second))
        print(f't≤{endpoint}, radius {delta}; u≤{u}; minimum Bernstein coefficient {min(first + second)}')


if __name__ == '__main__':
    main()
