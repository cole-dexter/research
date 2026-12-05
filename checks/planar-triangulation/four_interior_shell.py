"""Exhaust all five-boundary, four-noncollinear-interior saturated shells."""
from collections import Counter
from itertools import combinations, product
from math import gcd


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def area(a, b, p):
    return det((b[0]-a[0], b[1]-a[1]), (p[0]-a[0], p[1]-a[1]))


def edges(polygon):
    return zip(polygon, polygon[1:] + polygon[:1])


def lattice_length(a, b):
    return gcd(abs(b[0]-a[0]), abs(b[1]-a[1]))


def hull(points):
    ordered = sorted(set(points))

    def chain(rows):
        kept = []
        for p in rows:
            while len(kept) >= 2 and area(kept[-2], kept[-1], p) <= 0:
                kept.pop()
            kept.append(p)
        return kept[:-1]

    return chain(ordered) + chain(ordered[::-1])


def box(points):
    return product(*(range(min(axis), max(axis)+1) for axis in zip(*points)))


def candidates():
    cases = [
        ([(0,0),(1,0),(0,1),(1,1)], [(-1,-1),(2,2)]),
        ([(0,0),(1,0),(2,0),(0,1)], [(-1,-1),(-1,2),(5,-1)]),
        ([(1,0),(0,1),(-1,-1),(0,0)], [(-2,-2),(0,2),(2,0)])
    ]
    for inside, corners in cases:
        facets = list(edges(hull(inside)))
        outside = [
            p for p in box(corners) if p not in inside and
            all(area(a,b,p) >= -lattice_length(a,b) for a,b in facets)
        ]
        for boundary in combinations(outside, 5):
            polygon = hull(inside + list(boundary))
            sides = list(edges(polygon))
            if sum(det(a,b) for a,b in sides) != 11:
                continue
            if sum(lattice_length(a,b) for a,b in sides) != 5:
                continue
            if all(area(a,b,p) > 0 for a,b in sides for p in inside):
                yield inside, polygon


def shell_size(inside, polygon, scale):
    # Since (0,0) is in each H, a possible point belongs to (scale+1)Q.
    bounds = [((scale+1)*x,(scale+1)*y) for x,y in polygon]
    facets = []
    for a,b in edges(polygon):
        dx,dy = b[0]-a[0], b[1]-a[1]
        support = dx*a[1]-dy*a[0]
        distance = min(area(a,b,p) for p in inside)
        facets.append((dx,dy,scale*support,distance))
    total = 0
    for x,y in box(bounds):
        clearances = [dx*y-dy*x-offset for dx,dy,offset,_ in facets]
        if min(clearances) < 0 and all(v >= -f[3] for v,f in zip(clearances,facets)):
            total += 1
    return total


def main():
    polygons = list(candidates())
    types = Counter((tuple(h),len(q)) for h,q in polygons)
    assert sorted(types.values()) == [4,8,36] and len(polygons) == 48
    for scale in range(1,11):
        counts = Counter(shell_size(h,q,scale) for h,q in polygons)
        assert counts == {5*scale+1:42, 5*scale+2:6}
        assert max(counts) < 6*scale+3
    print("Verified all 48 polygons at ten scales.")


if __name__ == "__main__":
    main()
