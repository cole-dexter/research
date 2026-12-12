"""Exact finite checks for Theorem A in the triangular-summand manuscript.

Use Python 3.10+ and the standard library. The pairwise intersection check
reuses the exact Cramer's rule routine in the neighboring seven-points.py.
All projection values, costs and lower-plane slacks below are integers.
Finite tests supplement the arguments for arbitrary inputs in Section 2.
"""
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path


def projections(points, normals):
    return [tuple(sum(a*b for a, b in zip(p, n, strict=True))
                  for n in normals) for p in points]


def records(values, order):
    """List every record after the first site as a (position, ray) pair."""
    best = list(values[order[0]])
    out = []
    for i, site in enumerate(order[1:], 1):
        for k, v in enumerate(values[site]):
            if v > best[k]:
                out.append((i, k))
                best[k] = v
    return out


def maximum_records(values):
    """Optimize over all orderings by a longest path on running maxima."""
    @cache
    def best(state):
        score, choice = 0, None
        for i, value in enumerate(values):
            nxt = tuple(map(max, state, value))
            gain = sum(a < b for a, b in zip(state, nxt))
            if gain:
                total = gain + best(nxt)[0]
                if total > score:
                    score, choice = total, (i, nxt)
        return score, choice

    score, start = max((best(v)[0], i) for i, v in enumerate(values))
    order = [start]
    state = values[start]
    while best(state)[1] is not None:
        site, state = best(state)[1]
        assert site not in order
        order.append(site)
    order.extend(sorted(set(range(len(values))) - set(order)))
    assert len(records(values, order)) == score
    return score, order


def audit_lift(points, normals, values, order):
    """Verify each strict record witness, including full-site exposure.

    Multiplying by C below permits an integer quadratic term of coefficient
    one at every active site. Subtracting squared distance recovers the
    tangent plane to that quadratic.
    """
    D = 3 + 2 * max(abs(x) for v in values for x in v)
    C = 1 + max(sum((x-y)**2 for x, y in zip(a, b))
                for a, b in product(points, repeat=2))
    anchors = [(0, None)] + records(values, order)
    planes = []
    for pos, k in anchors:
        site = order[pos]
        h = D**(2*pos)
        t = 0 if k is None else D**(2*pos+1)
        slope = (0,)*len(points[0]) if k is None else normals[k]
        offset = sum(a*b for a, b in zip(points[site], slope))
        scores = [C * (h+t*(sum(a*b for a, b in zip(point, slope))-offset))
                  for point in points]
        for j, v in enumerate(order):
            assert (scores[v] == C*D**(2*j)) == (j == pos)
            assert scores[v] <= C*D**(2*j)
        quad = [z+sum((x-y)**2 for x, y in zip(points[site], point))
                for point, z in zip(points, scores)]
        planes.append((site, scores, quad))
    g = [max(quad[i] for _, _, quad in planes) for i in range(len(points))]
    for site, scores, _ in planes:
        assert scores[site] == g[site]
        assert all(z < g[i] for i, z in enumerate(scores) if i != site)
    for i, p in enumerate(points):
        active = next(q for _, _, q in planes if q[i] == g[i])
        for j, r in enumerate(points):
            tangent = active[j] - sum((x-y)**2 for x, y in zip(p, r))
            assert tangent <= g[j] and (tangent == g[j]) == (i == j)


def audit_record_formula(points, normals, expected):
    values = projections(points, normals)
    score, order = maximum_records(values)
    assert score == expected, (score, expected)
    audit_lift(points, normals, values, order)
    if len(points) <= 7:
        brute = max(len(records(values, p)) for p in permutations(range(len(points))))
        assert brute == expected


def audit_blocks(sizes, pair_tests):
    H = 1 + max(sizes)
    points = [(0, 0)]
    blocks = []
    for i, m in enumerate(sizes):
        blocks.append([])
        for t in range(1, m + 1):
            blocks[-1].append(len(points))
            points.append(((t, -H-t), (H, t), (-H-t, H))[i])
    normals = [(1, 0), (0, 1), (-1, -1)]
    K = 3 + sum(sizes)
    audit_record_formula(points, normals, K - min(sizes))
    values = projections(points, normals)
    ceiling = max(sum(len({v[k] for v in values if v[k] > a[k]}) for k in range(3))
                  for a in values)
    assert ceiling == K
    if max(sizes) - min(sizes) <= 1:
        assert K - min(sizes) == min(K, (2*K+2)//3 + 1)

    # Every mixed step yields a Cayley tetrahedron. Each boundary step
    # additionally contributes its pure bottom fan triangle.
    xyz = [p + (0,) for p in points] + [(-1, 0, 1), (0, -1, 1), (0, 0, 1)]
    geo["POINTS"].clear()
    geo["POINTS"].update(enumerate(xyz))
    top = [len(points)+j for j in range(3)]
    cells = [(0, *top)]
    for i in range(3):
        path = [0, *blocks[i], blocks[(i+1) % 3][0]]
        for p, q in zip(path, path[1:]):
            assert values[p][i] < values[q][i]
            cells.append((p, q, top[(i+1) % 3], top[(i+2) % 3]))
            if p:
                cells.append((0, p, q, top[(i+2) % 3]))
    assert sum(sum(xyz[j][2] for j in tet) == 2 for tet in cells) == K
    assert set().union(*cells) == set(range(len(xyz)))
    vol = geo["volume6"]
    absolute = [abs(vol(t)) for t in cells]
    assert min(absolute) > 0
    # Verify oriented face cancellation and that unpaired triangles lie
    # on their asserted side of every site of the configuration.
    opposite = {}
    for tet in cells:
        for v in tet:
            face = tuple(sorted(set(tet) - {v}))
            opposite.setdefault(face, []).append(vol((*face, v)))
    for face, sides in opposite.items():
        if len(sides) == 2:
            assert sides[0]*sides[1] < 0
        else:
            assert len(sides) == 1
            assert all(vol((*face, j))*sides[0] >= 0 for j in range(len(xyz)))
    # The Cayley hull volume is the sum of cones from O over the top and
    # the lateral facets. Top and the three upper edge triangles contribute
    # 1+3H, and the remaining triangles project to the bottom perimeter.
    hull = 1 + 3*H + sum((m-1)*H + m + H*(H+m) for m in sizes)
    assert sum(absolute) == hull
    if pair_tests:
        for a, b in combinations(cells, 2):
            expected = {xyz[v] for v in set(a).intersection(b)}
            assert geo["intersection_vertices"](a, b) == expected


if __name__ == "__main__":
    source = Path(__file__).with_name("seven-points.py")
    geo = run_path(str(source))
    audit_record_formula([(0, 0), (-2, -9), (8, 3), (-7, 6)],
                         [(-5, -1), (3, -4), (2, 5)], 5)
    audit_record_formula([(60, 0), (-30, 52), (-30, -52), (19, 5), (-14, 14), (-5, -19)],
                         [(-17, -2), (10, -14), (7, 16)], 8)
    print("Seven and nine sites: DP, exhaustive orders and strict witnesses agree.")
    # (3,4,-7) has the exact ordering of the three projections
    # (alpha,beta,gamma) in the strict family, including across layers.
    for L in range(1, 9):
        points = [(0, 0)]
        for ring in range(1, L+1):
            r = 3**ring
            points.extend([(r, 0), (0, r), (-r, -r)])
        normals = [(3, 4), (-7, 3), (4, -7)]
        levels = projections(points, normals)
        assert all(len(set(column)) == len(points) for column in zip(*levels))
        audit_record_formula(points, normals, 5*L)
    print("Strict projection orders: regular score 5L for L=1,...,8.")
    # Include K=6,...,15, asymmetry in each position and repeated projections.
    for sizes in product(range(1, 5), repeat=3):
        audit_blocks(sizes, sizes in [(1, 1, 1), (1, 2, 3), (2, 2, 2), (3, 3, 3), (4, 1, 2)])
    print("64 block triples: scores, record lifts, path ceilings, volumes and oriented faces passed.")
    print("Every pairwise face intersection passed on five chosen triples.")
