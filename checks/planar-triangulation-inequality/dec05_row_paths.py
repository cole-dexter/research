"""Direct finite tests of the row-path and terminal inequalities on exact planar point sets."""

from functools import lru_cache
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def subsets(points):
    for mask in range(1 << len(points)):
        yield frozenset(point for i, point in enumerate(points) if mask >> i & 1)


def cross(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


@lru_cache(maxsize=24000)
def geometry(points):
    """Return the triangle count, strict interior sites and strict hull vertices."""
    if len(points) <= 2:
        return 0, frozenset(), ()
    ordered = sorted(points)

    def chain(vertices):
        hull = []
        for point in vertices:
            while len(hull) >= 2 and cross(hull[-2], hull[-1], point) <= 0:
                hull.pop()
            hull.append(point)
        return hull[:-1]

    hull = chain(ordered) + chain(reversed(ordered))
    if len(hull) < 3:
        return 0, frozenset(), ()
    edges = list(zip(hull, hull[1:] + hull[:1]))
    interior = frozenset(p for p in points if all(cross(a,b,p) > 0 for a,b in edges))
    return len(points) + len(interior) - 2, interior, hull


def twice_gain(a, b):
    sums = frozenset((x+u, y+v) for x,y in a for u,v in b)
    return geometry(sums)[0] - geometry(a)[0] - geometry(b)[0]


def profile(points):
    """Compute the missing endpoint count from occupied strictly interior sites."""
    triangle_count, interior, _ = geometry(points)
    assert triangle_count > 0
    heights = sorted({y for x,y in points})
    widths = [sum(y == height for x,y in points) - 1 for height in heights]
    marks = [
        0 if j == 0 or j == len(heights)-1
        else 1 + sum(y == height for x,y in interior) - widths[j]
        for j, height in enumerate(heights)
    ]
    assert all(mark in (0,1,2) for mark in marks)
    return widths, marks


def path_bound(terminal, points):
    """Return the largest lower bound for twice the mixed gain among all row paths."""
    widths, marks = profile(points)
    terminal_widths, terminal_marks = profile(terminal)
    assert not any(terminal_marks)
    best = {(0,0): 0}
    for j in range(len(widths)):
        for k in range(len(terminal_widths)):
            choices = []
            if j > 0:
                choices.append(best[j-1,k] + 2*terminal_widths[k])
            if k > 0:
                choices.append(best[j,k-1] + 2*widths[j] + marks[j])
            if choices:
                best[j,k] = max(choices)
    return best[len(widths)-1,len(terminal_widths)-1]


def test_sets():
    terminals = [
        h for h in subsets(tuple(product(range(3), (0,3)))) if geometry(h)[0]
    ]
    terminals.append(frozenset({(0,0), (1,0), (2,0), (0,1), (1,1), (0,2)}))
    corners = frozenset({(0,0), (0,8), (6,0), (6,8)})
    companions = [corners | subset for subset in subsets(tuple(product((1,2,4), (1,4,6))))]
    rng = Random(19711)
    for _ in range(320):
        points = frozenset(
            (x,y) for x in range(-4,5) for y in (-4,-1,0,2,6,9)
            if rng.randrange(5) == 0
        )
        if geometry(points)[0]:
            companions.append(points)
    return terminals, companions


def main():
    terminals, companions = test_sets()
    total = point = segment = planar = nonproduct = endpoint_equalities = 0
    for h in terminals:
        s = geometry(h)[0]
        for companion in companions:
            outer_count, inner_sites, _ = geometry(companion)
            i = len(inner_sites)
            x = twice_gain(h,companion)
            assert x >= path_bound(h,companion)
            assert x*x >= 4*s*outer_count
            total += 1
            if not i:
                continue
            w = twice_gain(h,inner_sites)
            inner_count = geometry(inner_sites)[0]
            if inner_count:
                assert w >= path_bound(h,inner_sites)
                planar += 1
            elif i == 1:
                point += 1
            else:
                segment += 1
            outer = x*x - 4*s*outer_count
            inner = w*w - 4*s*inner_count
            mixed = x*w - 8*s*(i-1)
            assert outer >= 0 and inner >= 0
            if mixed < 0:
                nonproduct += 1
                assert outer*inner >= mixed*mixed
            if min(outer,inner) == 0:
                endpoint_equalities += 1
    print("row path / endpoint cases, point/segment/planar inner, nonproduct, endpoint equality:",
          [total,point,segment,planar,nonproduct,endpoint_equalities])


if __name__ == "__main__":
    main()
