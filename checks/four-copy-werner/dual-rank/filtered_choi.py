"""Exact projected Choi and partial-transpose certificate for weights (1,1,4)/6.

Run with Python 3 from the repository root. All arithmetic is integral or rational.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

from charge_pairs import group_for, h, orbit
from fixed_charge import WORDS, ppt_numerator

# Each positive weight multiplies 54 times the partial-transpose ray expectation.
RAYS = (
    (Fraction(68144185, 311107158),
     (4,-1,-1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,0,-1,0,0,-1,-1,1,-1,0,0,1,0,1)),
    (Fraction(12532482, 17283731),
     (0,-1,-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,2,1,0,0,1,1,1,1,0,0,-1,-2,-1)),
    (Fraction(58966, 17283731),
     (9,-1,-1,-20,-19,-20,17,17,18,-20,-19,-20,18,18,20,-1,2,2,17,17,18,-1,2,2,-19,-17,-19)),
    (Fraction(10185, 17283731),
     (80,13,13,26,-53,26,-13,-13,-79,26,-53,26,-66,-66,27,0,53,53,-13,-13,-79,0,53,53,-40,79,-40)),
)


def choi_entry(u, v):
    """Diagonal of nine times the lifted cyclic Choi test in the residual Bell basis."""
    if v[1:] != (0, 0):
        return 0
    return 2 * (u[0] == 0) + (u[0] == 2) - 3 * (u[0] == v[0] == 0)


def check_certificate():
    group = group_for([(1, 0)])
    assert len(group) == 6
    assert all(weight > 0 and len(ray) == 27 for weight, ray in RAYS)
    sums = Counter()
    for u, v in product(WORDS, repeat=2):
        target = (h(u, v, (0, 0)) + h(u, v, (1, 0)) + 4*h(u, v, (2, 0))) / 6
        ppt = sum(weight * ppt_numerator(ray, u, v) for weight, ray in RAYS)
        sums[orbit(u, v, group)] += 32*target - 24*choi_entry(u, v) - ppt
    assert len(sums) == 18 and min(sums.values()) == 0
    print(f'All {len(sums)} orbit sums are nonnegative; {sum(x == 0 for x in sums.values())} vanish.')


def physical_word(t, i, j, k):
    return ((t+i) % 3, (t+j) % 3, (t+k) % 3, (t-i-j-k) % 3)


def physical_energy(coefficients):
    """Construct 9 L ⊗ |+,+,1><+,+,0| directly in physical coordinates."""
    entries = Counter()
    for t, i, j, r, s in product(range(3), repeat=5):
        for shift, value in enumerate(coefficients):
            if value:
                row = physical_word(t+shift, i, j, 1)
                col = physical_word(t, r, s, 0)
                entries[row, col] += value
    terms = []
    for mask in range(16):
        keep = [i for i in range(4) if not (mask >> i) & 1]
        trace = [i for i in range(4) if (mask >> i) & 1]
        partial = Counter()
        for (row, col), value in entries.items():
            if all(row[i] == col[i] for i in trace):
                partial[tuple((row[i], col[i]) for i in keep)] += value
        terms.append(sum(value**2 for value in partial.values()))
    energy = sum(Fraction(-1, 2)**mask.bit_count() * value for mask, value in enumerate(terms))
    return energy / terms[0]


if __name__ == '__main__':
    check_certificate()
    for coefficients, expected in [((1,0,0), Fraction(3,4)), ((0,1,0), Fraction(3,4)),
                                   ((0,0,1), Fraction(-3,8)), ((1,1,-2), 0)]:
        assert physical_energy(coefficients) == expected
    print('Physical partial traces reproduce (3/4, 3/4, -3/8) and the rank-two equality case.')
