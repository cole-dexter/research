"""Exact affine-system and permutation checks for eight-slot triangle projections."""
from collections import Counter
from functools import reduce
from itertools import combinations
from math import gcd


def cross(a, b, p):
    return (b[0]-a[0])*(p[1]-a[1]) - (b[1]-a[1])*(p[0]-a[0])


def hull(points):
    def half(row):
        keep = []
        for p in row:
            while len(keep) >= 2 and cross(keep[-2], keep[-1], p) <= 0:
                keep.pop()
            keep.append(p)
        return keep[:-1]
    return half(points) + half(points[::-1])


def shape(points):
    h = hull(points)
    if len(h) < 3:
        return 0, len(points)
    inside = sum(all(cross(a,b,p) > 0 for a,b in zip(h, h[1:]+h[:1])) for p in points)
    aligned = max(sum(cross(a,b,p) == 0 for p in points) for a,b in combinations(points,2))
    return inside, aligned


def height_sets():
    return [ts for ts in combinations(range(8), 5) if ts[0] == 0]


def compositions(n):
    if n == 0:
        yield ()
        return
    for length in range(1, min(5,n)+1):
        for tail in compositions(n-length):
            yield (length,) + tail


def check_none():
    choices = [p for p in compositions(6) if sum(s*(s-1)//2 for s in p) >= 2]
    counts = Counter()
    def walk(order, boundary):
        if order == (5,4,3,2,1,0):
            counts[len(boundary)] += 1
            return
        for partition in choices:
            start = 0
            next_order, new_extremes = [], set()
            for length in partition:
                block = order[start:start+length]
                if block != tuple(sorted(block)):
                    break
                if start == 0 or start+length == 6:
                    new_extremes.update(block)
                next_order.extend(reversed(block))
                start += length
            else:
                walk(tuple(next_order), boundary | new_extremes)
    walk(tuple(range(6)), {0,5})
    assert counts == {5:28, 6:28}
    return counts


def normalize(row):
    g = reduce(gcd, row)
    if not g:
        return (0,0,0,0)
    if next(x for x in row if x) < 0:
        g = -g
    return tuple(x//g for x in row)


def eliminate(row, pivot, equation):
    return tuple(x*equation[pivot] - row[pivot]*y for x,y in zip(row,equation))


def pivot(row):
    return next(i for i,x in enumerate(row) if x)


def add_equation(basis, reduced_equation):
    # The candidate difference was already reduced by every existing pivot.
    p = pivot(reduced_equation)
    assert p < 3 and all(reduced_equation[pivot(e)] == 0 for e in basis)
    rows = [normalize(eliminate(e,p,reduced_equation)) if e[p] else e for e in basis]
    rows.append(reduced_equation)
    return tuple(sorted(rows,key=pivot))


def solve_one(heights, double):
    h = (double,double) + tuple(y for y in heights if y != double)
    xs = [(0,0,0,0),(0,0,0,1),(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0)]
    slopes = [tuple((v-u)*(420//(h[j]-h[i])) for u,v in zip(xs[i],xs[j]))
              for i,j in combinations(range(6),2) if h[i]!=h[j]]
    assert len(slopes) == 14
    seen, leaves = set(), set()
    def visit(basis):
        if basis in seen:
            return
        seen.add(basis)
        # Reduce all forms by the same scaling, retaining equal numerical slope values.
        reduced = slopes
        for e in basis:
            reduced = [eliminate(row,pivot(e),e) for row in reduced]
        freq = Counter(reduced)
        single = [row for row in freq if freq[row] == 1]
        if not single:
            leaves.add(basis)
            return
        options = []
        for row in single:
            equations = {normalize(tuple(a-b for a,b in zip(row,other)))
                         for other in freq if row[:3] != other[:3]}
            if not equations:
                return
            options.append(equations)
        for eq in min(options,key=len):
            visit(add_equation(basis,eq))
    visit(())
    return h, leaves
