"""Exact PPT certificates for the two global four-qutrit Weyl charge classes.

Run with Python 3.10 or later. Uses only integer and rational arithmetic.
"""
from fractions import Fraction as F
from itertools import product

WORDS = tuple(product(range(3), repeat=3))
INDEX = {w: i for i, w in enumerate(WORDS)}


def sparse_ray(entries):
    return tuple(entries.get(i, 0) for i in range(27))


NEUTRAL = (
    (F(81, 8), sparse_ray({1: 1, 2: -1})),
    (F(405, 4), sparse_ray({14: 1, 16: 1})),
    (F(243, 16), sparse_ray({14: 1, 25: 1})),
)

CHARGED = (
    (F(291, 140), (2,0,0,0,-1,0,0,0,-1,0,-1,0,-1,-1,1,0,1,1,0,0,-1,0,1,1,-1,1,-1)),
    (F(783,1960), (-1,-1,-1,-1,1,-1,-1,-1,-2,-1,1,-1,1,1,0,-1,0,0,-1,-1,-2,-1,0,0,-2,0,-2)),
    (F(171, 280), (0,-2,2,-1,0,1,1,-1,0,-1,0,1,-2,2,0,0,1,-1,1,-1,0,0,1,-1,2,0,-2)),
    (F(36, 35), (0,0,0,1,0,-1,1,-1,0,-1,0,1,0,0,0,0,2,-2,-1,1,0,0,-2,2,0,0,0)),
    (F(351,1960), (0,0,0,0,1,0,0,0,-2,0,1,0,1,1,-1,0,-1,-1,0,0,-2,0,-1,-1,-2,-1,-2)),
)


def physical_label(u, v, charge):
    a, b = charge
    return tuple(
        ((a + x) % 3, (b + y - sum(v)) % 3)
        for x, y in zip((*u, -sum(u)), (*v, 0))
    )


def orbit_key(letters, group):
    return min(
        tuple(sorted(((a*x + b*y) % 3, (c*x + d*y) % 3) for x, y in letters))
        for a, b, c, d in group
    )


def ppt_numerator(z, u, v):
    # Equals 54 times <z|Bell(u,v)^Gamma|z>, with |z> = sum_x z_x|x,-x>.
    total = 0
    for i, x in enumerate(WORDS):
        y = tuple((a-b) % 3 for a, b in zip(u, x))
        phase = sum(c*(a-b) for a, b, c in zip(x, y, v)) % 3
        total += z[i] * z[INDEX[y]] * (3*(phase == 0) - 1)
    return total


def check(charge, rays, bound, expected_orbits):
    A, B = charge
    group = [(a,b,c,d) for a,b,c,d in product(range(3), repeat=4)
             if (a*d-b*c) % 3 and (a*A+b*B) % 3 == A and (c*A+d*B) % 3 == B]
    assert all(weight > 0 and len(z) == 27 for weight, z in rays)
    slacks = {}
    for u, v in product(WORDS, repeat=2):
        letters = physical_label(u, v, charge)
        key = orbit_key(letters, group)
        h = F(-1, 2) ** letters.count((0, 0))
        ppt = sum(weight * ppt_numerator(z, u, v) / 54 for weight, z in rays)
        slacks[key] = slacks.get(key, F(0)) + h - bound - ppt
    assert len(slacks) == expected_orbits and min(slacks.values()) == 0
    print(f"Charge {charge}: all {len(slacks)} exact orbit sums nonnegative; "
          f"minimum slack = 0, residual lower bound = {bound}.")


if __name__ == "__main__":
    check((0, 0), NEUTRAL, F(-5, 16), 7)
    check((1, 0), CHARGED, F(-3, 8), 18)
