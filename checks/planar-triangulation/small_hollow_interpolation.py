"""Exact scalar certificates for small planar terminal hulls of sufficient degree."""
from bisect import bisect_left
from math import isqrt


DEGREES = {2: 3, 3: 4, 4: 6, 5: 7, 6: 8, 7: 9}
LIMIT = 10000


def ceil_sqrt(n):
    root = isqrt(n)
    return root + (root * root != n)


def gain_bounds(s, d, size):
    # Q[g] is the largest mass that the relaxed sectional history can
    # put into budget g. Each positive mass u needs a later reserve >=u.
    threshold = d - s + 1
    affordable = [0]
    while affordable[-1] < size:
        g = len(affordable)
        mass = affordable[-1]
        if g - d >= threshold:
            mass = max(mass, g - d + affordable[g - d])
        for u in range(1, min(threshold - 1, (g - s + 1) // 2) + 1):
            mass = max(mass, u + affordable[g - (s - 1 + u)])
        affordable.append(mass)
    return [bisect_left(affordable, q) for q in range(size + 1)]


def copositive(x, w, s, n, i, terminal_mass):
    # x,w bound twice the actual gains. Coefficients are scaled by four.
    deficit = 8 * s * (i - 1) - x * w
    if deficit <= 0:
        return True
    d0 = x*x - 4*s*(n + i - 2)
    d1 = w*w - 4*s*terminal_mass
    return d0 >= 0 and d1 >= 0 and d0*d1 >= deficit*deficit


def check_size(s, d):
    gain = gain_bounds(s, d, LIMIT + 5)
    # Endpoint for i=0 is the published boundary-pair theorem. All N>=100
    # and all denser interior sets follow from the written estimates.
    endpoints = 0
    for n in range(4, 100):
        for i in range(1, n - 2):
            if 9*(i - 1) >= n - 1:
                continue
            x = gain[n] + gain[i] - s
            if n - i >= 4:
                x = max(x, s + n - 2 - 3*i)
            assert x*x >= 4*s*(n + i - 2) and x >= 0
            endpoints += 1
    assert endpoints == 581
    missed_products = 0
    exceptional = 0
    for i in range(3, LIMIT + 1):
        max_j = min(i - 3, 1 + ((2*s - d)**2 * (i - 1) - 1) // (d*d))
        x_floor = gain[i + 3] + gain[i] - s
        # All smaller j improve the boundary-deletion estimate.
        if i - max_j >= 4 and x_floor * (s+i-2-3*max_j) >= 8*s*(i-1):
            continue
        for j in range(max_j + 1):
            w = ceil_sqrt(4*s*(i + j - 2))
            if i-j >= 4:
                w = max(w, s + i - 2 - 3*j)
            if j > 0:
                w = max(w, gain[i] + gain[j] - s)
            x = max(x_floor, w + 2*(s + 2))
            if x*w >= 8*s*(i - 1):
                continue
            missed_products += 1
            # For all larger n each bound for x is nondecreasing. Stop
            # only after the product proves the comparison for the tail.
            for n in range(i + 3, len(gain)):
                current = max(x, gain[n] + gain[i] - s, ceil_sqrt(4*s*(n+i-2)))
                if n-i >= 4:
                    current = max(current, s+n-2-3*i)
                if current*w >= 8*s*(i - 1):
                    break
                exceptional += 1
                assert copositive(current, w, s, n, i, i + j - 2)
            else:
                raise AssertionError('Uncertified large-n tail')
    for i in range(2, s-1):
        w = 2*(i-1)
        for n in range(i + 3, 4*s + 2 - i):
            x = max(w + 2*(s+2), gain[n] + gain[i] - s, ceil_sqrt(4*s*(n+i-2)))
            assert copositive(x, w, s, n, i, 0)
    return missed_products, exceptional


if __name__ == '__main__':
    counts = [check_size(s, d) for s, d in DEGREES.items()]
    assert counts == [(0, 0), (1, 2), (0, 0), (3, 3), (20, 42), (3226, 23013)]
    print('Certified all six sizes, including', sum(n for _, n in counts),
          'non-product comparisons at planar successors.')
