"""Reconstruct the examples in matched-sector-obstruction.md using integer arithmetic."""
from math import gcd

from common_ray_triangles import add, det, edges, hull, scaled, sites, triangle_count, turn


def double_area(polygon):
    return sum(det(p, q) for p, q in edges(polygon))


def directions(polygon):
    return [(q[0]-p[0], q[1]-p[1]) for p, q in edges(polygon)]


def check(rays, a, b, factor, local_expected, counts_expected):
    """The counts tuple records tau(A), tau(B), tau(U), tau(C), extra sites and holes."""
    origin = (0, 0)
    p = [scaled(ray, factor*n) for ray, n in zip(rays, a)]
    q = [scaled(ray, n) for ray, n in zip(rays, b)]
    assert all(gcd(x, y) == 1 for x, y in rays)
    for polygon in (p, q):
        assert len(hull(polygon)) == len(rays)
        assert all(turn(v, w, origin) > 0 for v, w in edges(polygon))
    if factor > 1:
        assert all(turn(v, w, z) > 0 for v, w in edges(p) for z in q)
    if len(rays) == 4:
        assert all(det(v, w) != 0 for v in directions(p) for w in directions(q))
        assert det(rays[0], rays[2]) and det(rays[1], rays[3])

    local_counts, union = [], set()
    for (v, w), (x, y) in zip(edges(p), edges(q)):
        left, right = [origin, v, w], [origin, x, y]
        local = add(sites(left), sites(right))
        local_hull = hull(add(left, right))
        assert local == sites(local_hull)
        local_counts.append(triangle_count(local, local_hull))
        union.update(local)
    assert local_counts == local_expected

    a_sites, b_sites = sites(p), sites(q)
    full = add(a_sites, b_sites)
    full_hull = hull(add(p, q))
    ta, tb = triangle_count(a_sites, p), triangle_count(b_sites, q)
    tu, tc = triangle_count(union, hull(union)), triangle_count(full, full_hull)
    assert ta == double_area(p) and tb == double_area(q)
    assert (ta, tb, tu, tc, len(full-union), len(sites(full_hull)-full)) == counts_expected
    assert sum(local_counts) <= tu
    assert 0 < tu-ta-tb and (tu-ta-tb)**2 < 4*ta*tb
    assert tc-ta-tb > 0 and (tc-ta-tb)**2 > 4*ta*tb
    if len(rays) == 4:
        lost_vertex = (p[1][0]+q[3][0], p[1][1]+q[3][1])
        assert lost_vertex in full_hull and lost_vertex not in union
    print(f"{len(rays)} rays, first polygon scale {factor}:")
    print(f"  local counts {local_counts}, total {sum(local_counts)}")
    print(f"  A, B, union, full: {ta}, {tb}, {tu}, {tc}")
    print(f"  cross-sector sites {len(full-union)}, full-sum holes {len(sites(full_hull)-full)}")


def main():
    four = [(1, 0), (0, 1), (-1, -1), (8, -1)]
    a4, b4 = [12, 12, 1, 1], [8, 1, 12, 13]
    check(four, a4, b4, 1, [344, 312, 1647, 428],
          (177, 1528, 2743, 4681, 975, 21))
    check(four, a4, b4, 14, [30920, 6396, 6444, 6824],
          (34692, 1528, 50752, 78430, 13923, 21))

    five = [(1, 0), (0, 1), (-1, 0), (0, -1), (2, -1)]
    a5, b5 = [9, 9, 1, 1, 1], [2, 1, 1, 9, 9]
    check(five, a5, b5, 1, [119, 28, 28, 200, 189],
          (102, 192, 573, 690, 63, 0))
    check(five, a5, b5, 10, [8462, 1081, 289, 722, 2538],
          (10200, 192, 13182, 14352, 630, 0))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
