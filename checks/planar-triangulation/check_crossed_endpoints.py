"""Replay the crossed row-endpoint example. Run with python3 -I on this file."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def defects(profile):
    """Test each ordinate against every chord through two other ordinates."""
    return [
        int(any((j - i) * value > (j - k) * profile[i] + (k - i) * profile[j]
                for i in range(k) for j in range(k + 1, len(profile))))
        for k, value in enumerate(profile)
    ]


def minimum_gain(a, b):
    r, s = len(a) - 1, len(b) - 1
    sums = [set() for _ in range(r + s + 1)]
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            sums[i + j].add(v + w)
    da, db, dc = defects(a), defects(b), defects([min(level) for level in sums])
    path_gains = []
    for horizontal in combinations(range(r + s), r):
        i = j = gain = 0
        for step in range(r + s - 1):
            if step in horizontal:
                i += 1
            else:
                j += 1
            level = i + j
            smaller = sum(z < a[i] + b[j] for z in sums[level])
            gain += 2 * smaller + dc[level] - da[i] - db[j]
        path_gains.append(gain)
    assert len(path_gains) == comb(r + s, r) == 126
    return min(path_gains)


def rows(left, right):
    return {(x, y) for y, (lo, hi) in enumerate(zip(left, right))
            for x in range(lo, hi + 1)}


def rectangle_count(points):
    """The four occupied corners imply that the bounding box is the hull."""
    xs, ys = zip(*points)
    xext, yext = (min(xs), max(xs)), (min(ys), max(ys))
    assert set(product(xext, yext)) <= points
    boundary = sum(x in xext or y in yext for x, y in points)
    return 2 * len(points) - boundary - 2


if __name__ == "__main__":
    left_a, right_a = [0, 1, 0, 0, 0], [5, 4, 4, 4, 5]
    left_b, right_b = [0, 1, 1, 1, 1, 0], [6, 6, 6, 5, 6, 6]
    neg_a, neg_b = [-v for v in right_a], [-v for v in right_b]
    assert [sum(defects(v)) for v in (left_a, left_b, neg_a, neg_b)] == [1, 4, 3, 1]
    assert (minimum_gain(left_a, left_b), minimum_gain(neg_a, neg_b)) == (3, 2)
    a, b = rows(left_a, right_a), rows(left_b, right_b)
    c = {(x + u, y + v) for x, y in a for u, v in b}
    ta, tb, tc = map(rectangle_count, (a, b, c))
    assert (ta, tb, tc) == (36, 55, 194)
    assert Fraction(9, 4) * ta + Fraction(9, 5) * tb == 180 <= tc
    print("126 paths; minimum gains 3 and 2; triangulation counts 36, 55, 194.")
