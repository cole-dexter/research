"""Exact four-dimensional examples for the flag lemma and its applications."""

from functools import lru_cache
from itertools import combinations, product
from math import comb


@lru_cache(maxsize=None)
def det(rows):
    """Laplace expansion along the first column, with integer minors."""
    if not rows:
        return 1
    return sum((-1)**i * row[0] * det(tuple(r[1:] for j, r in enumerate(rows) if j != i))
               for i, row in enumerate(rows) if row[0])


def cells(a, b, heights, witnesses=None):
    # A Cayley point has four spatial coordinates, a color and a constant.
    base = [p + (0, 1) for p in a] + [p + (1, 1) for p in b]
    lifted = [p + (h,) for p, h in zip(base, heights, strict=True)]
    used = set()
    counts = [0] * 5
    for indices in combinations(range(len(base)), 6):
        orientation = det(tuple(base[i] for i in indices))
        if not orientation:
            continue
        facet = tuple(lifted[i] for i in indices)
        # Each product is orientation squared times the vertical residual.
        signs = [orientation * det(facet + (p,)) for j, p in enumerate(lifted)
                 if j not in indices]
        if min(signs) < 0:
            continue
        assert min(signs) > 0, "nonsimplicial lower facet"
        if witnesses is not None:
            face = tuple(i for i in indices if i < len(a))
            partner = tuple(i - len(a) for i in indices if i >= len(a))
            witnesses.setdefault(face, set()).add(partner)
        used.update(indices)
        k = sum(i < len(a) for i in indices) - 1
        counts[k] += 1
    assert len(used) == len(base)
    det.cache_clear()
    return tuple(counts)


O, X, Z, W = ((0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
segments = (O, X, Z, (0, 1, 1, 0), W, (1, 1, 0, 1))
prism = tuple(p[:3] + (t,) for t in (0, 1) for p in segments[:4])
simplex = segments[:5]
# Edges among O, X and X+Y realize the three parallel directions.
parallel = (O, X, (1, 1, 0, 0), Z, W)
height_b = (0, 11, -35, 48, 83)
for name, a, b, height_a, expected in [
    ("three segments", segments, simplex, (0, 0, 0, 0, 0, 1), (1, 3, 3, 3, 3)),
    ("parallel triangle", segments, parallel, (0, 0, 0, 0, 0, 1), (1, 3, 4, 4, 3)),
    ("prism", prism, simplex, (0, 0, 0, 0, 1, 2, 3, 4), (1, 2, 3, 4, 4)),
]:
    counts = cells(a, b, height_a + height_b)
    assert counts == expected, (name, counts)
    weight = sum(comb(4, k) * n for k, n in enumerate(counts))
    assert weight >= (37 if a == prism else 30)
    print(name, "A heights", height_a, "B heights", height_b,
          "counts by A dimension 0 to 4", counts, "weight", weight)

# A nonsimplex partner with repeated projections. The first two slopes in
# the flag are -(z+w) and -y, with a relative scale of 1/10000.
Y = (0, 1, 0, 0)
a = (O, X, (2, 0, 0, 0), Y, Z, W)
b = (O, X, Y, (0, -1, 0, 0), Z, (0, 0, -1, 0), W, (0, 0, 0, -1))
height_a = (0, -1, 0, 0, 0, 0)
g_b = (0, 15, 91, 97, 99, 101, 103, 107)
height_b = tuple(g - 10000*y - 10**8*(z+w)
                 for (_, y, z, w), g in zip(b, g_b, strict=True))
witnesses = {}
counts = cells(a, b, height_a + height_b, witnesses)
assert counts == (8, 16, 14, 8, 2)
# The projection along X keeps O at its center. The projection along X,Y
# keeps +Y. Demand the entire corresponding star over each small simplex.
for interval in [(0, 1), (1, 2)]:
    assert witnesses[interval] == set(product((0,), (2, 3), (4, 5), (6, 7)))
    assert witnesses[interval + (3,)] == set(product((2,), (4, 5), (6, 7)))
print("Nonsimplex partner, counts", counts,
      "including 16 cells on the flagged edge and 8 on the flagged triangle.")
