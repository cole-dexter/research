"""Exact geometric checks for the four-row theorem inside the four-site ternary check.

Usage: python3 four_rows.py.  All screening conditions are necessary for a
negative Schmidt-rank-two witness, as proved in four-rows.md.
"""

from collections import Counter
from itertools import combinations, product

H = [x for x in product(range(3), repeat=4) if sum(x) % 3 == 0]


def dist(x, y):
    return sum(a != b for a, b in zip(x, y))


def is_corner(x, y, z):
    moving_y = {i for i in range(4) if x[i] != y[i]}
    moving_z = {i for i in range(4) if x[i] != z[i]}
    return len(moving_y) == len(moving_z) == 2 and not (moving_y & moving_z)


def reason(S):
    if any(len({x[i] for x in S}) <= 2 for i in range(4)):
        return "two-level site"
    if all(
        (dist(x, y) + dist(y, z) + dist(z, x)) % 2 == 0
        for x, y, z in combinations(S, 3)
    ):
        return "positive sign matrix"
    if not any(is_corner(x, y, z) for x in S for y, z in combinations(S, 2)):
        return "no corner"
    return "survives"


if __name__ == "__main__":
    for n in (3, 4, 5):
        # Translate an arbitrary member to zero; all sites and tests are translation invariant.
        stats = Counter(reason((H[0],) + S) for S in combinations(H[1:], n - 1))
        print(n, stats)
        if n <= 4:
            assert stats["survives"] == 0
