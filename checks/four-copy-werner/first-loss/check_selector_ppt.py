"""Exact twirled two-replica partial-transpose tests for the selector mass."""

from fractions import Fraction
from itertools import combinations
from math import comb, prod


def ppt_row(logical_bell, physical_bells):
    """One partial-transpose eigenvalue row, with a common positive scale."""
    row = []
    for count in range(5):
        logical_sign = (-1) ** count
        logical = Fraction(1 + logical_sign * 2 * logical_bell, 2 + logical_sign)
        physical = 0
        for sites in combinations(range(4), count):
            multipliers = []
            for site in range(4):
                sign = -1 if site in sites else 1
                bell = int(site < physical_bells)
                multipliers.append(Fraction(1 + sign * 3 * bell, 3 + sign))
            physical += prod(multipliers)
        row.append(768 * logical * physical / comb(4, count))
    return row


def main():
    rows = [ppt_row(0, 1), ppt_row(0, 2), ppt_row(1, 0)]
    assert rows == [[4, 15, 4, -12, -32], [16, 24, -8, -48, 64],
                    [3, -6, 12, -24, 48]]
    for k in range(5):
        rhs = (-128 + 632 * (k % 2) + 14 * rows[0][k]
               + 3 * rows[1][k] + 8 * rows[2][k])
        assert rhs == 738 * (k == 1)
    p = [Fraction(22, 41), Fraction(5, 123), Fraction(15, 82),
         Fraction(103, 492), Fraction(5, 164)]
    assert min(p) >= 0 and sum(p) == 1 and p[1] + p[3] == Fraction(1, 4)
    for logical in range(2):
        for physical in range(5):
            assert sum(x * y for x, y in zip(p, ppt_row(logical, physical))) >= 0
    print("All ten PPT rows and the dual identity verified. Relaxed minimum = 5/123.")


if __name__ == '__main__':
    main()
