"""Examine all distinct exact equality pairs emitted by the two structured searches."""

from pathlib import Path
from math import gcd
from functools import reduce
from collections import Counter
from oracle_geometry import borders, hull, T, union


def unrow(a):
    return {
        (x, y) for y, m in enumerate(a) for x in range(m.bit_length()) if (m >> x) & 1
    }


def relative_shape(A):
    h = hull(A)
    u, v = h[0]
    h = [(x - u, y - v) for x, y in h]
    g = reduce(gcd, (abs(x) for p in h for x in p))
    return tuple((x // g, y // g) for x, y in h)


def sublattice_point_check(A, B):
    from itertools import combinations

    aa = sorted(A)
    bb = sorted(B)

    def diffs(pp):
        return [(x - pp[0][0], y - pp[0][1]) for x, y in pp[1:]]

    V = diffs(aa) + diffs(bb)
    idx = reduce(gcd, (abs(x * v - y * u) for (x, y), (u, v) in combinations(V, 2)), 0)
    for pts in (aa, bb):
        X = set(pts)
        i, e = borders(X, True)
        for x, y in (i | e) - X:
            dx = x - pts[0][0]
            dy = y - pts[0][1]
            if all((u * dy - v * dx) % idx == 0 for u, v in V):
                return False, idx
    return True, idx


def sat(A):
    i, e = borders(A, True)
    return len(i | e) == len(A)


for name in ("rows", "holes"):
    p = Path(name + "-eq.tsv")
    pairs = set()
    case = Counter()
    example = {}
    for line in p.read_text().splitlines():
        m = list(map(int, line.split()))
        if len(m) != 24:
            continue
        a, b = tuple(m[:12]), tuple(m[12:])
        pairs.add(tuple(sorted([a, b])))
    for a, b in pairs:
        A, B = unrow(a), unrow(b)
        ta, tb, tc = T(A), T(B), T(union(A, B))
        assert tc >= ta + tb and (tc - ta - tb) ** 2 == 4 * ta * tb
        tag = (relative_shape(A) == relative_shape(B), sat(A), sat(B))
        case[tag] += 1
        if tag not in example:
            example[tag] = (a, b)
    print(
        name,
        "distinct exact row-mask pairs",
        len(pairs),
        "(homothetic hulls, Z²-saturated A,B):",
        dict(case),
    )
    assert case == (
        {(True, True, True): 4}
        if name == "rows"
        else {(True, True, True): 516, (True, False, False): 2}
    )
    for key, ab in example.items():
        if not all(key):
            print("exceptional", key, ab)
    for a, b in pairs:
        A, B = unrow(a), unrow(b)
        if not sat(A) or not sat(B):
            assert sublattice_point_check(A, B) == (True, 2)
            print(
                "common affine lattice saturation and index",
                sublattice_point_check(A, B),
            )
