"""Projection classification for planar hexads with two strict interior points.

Classifies cases of zero, one, or multiple directions in which precisely one
unordered pair is identified. Uses only Python standard-library exact arithmetic.
"""
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations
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


def has_wide_simple_direction(points):
    for a,b in combinations(points, 2):
        t = sorted({cross(a,b,p) for p in points})
        if len(t) == 5:
            delta = [x - t[0] for x in t]
            if delta[-1] > 5 * reduce(gcd, delta):
                return True
    return False


def height_sets():
    return [ts for ts in combinations(range(6), 5) if ts[0] == 0]


def check_multiple():
    types = height_sets()
    count = Counter()
    orders = {(t,z): set(permutations(t + (z,))) for t in types for z in t}
    for a in types:
        for x in a:
            xs = sorted(a + (x,))
            for b in types:
                for y in b:
                    for ys in orders[b,y]:
                        p = tuple(sorted(zip(xs, ys)))
                        if len(set(p)) != 6:
                            continue
                        inside, aligned = shape(p)
                        if inside < 2 or aligned >= 4:
                            continue
                        if not has_wide_simple_direction(p):
                            raise AssertionError(p)
                        count[inside] += 1
    assert count == {2:60680, 3:3672}
    return count


def compositions(n):
    if n == 0:
        yield ()
        return
    for length in range(1, min(3,n)+1):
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
    slopes = [tuple((v-u)*(60//(h[j]-h[i])) for u,v in zip(xs[i],xs[j]))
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


def check_one():
    counts, survivors = Counter(), []
    for heights in height_sets():
        for double in heights:
            h, leaves = solve_one(heights, double)
            for basis in leaves:
                if len(basis) != 3:
                    raise AssertionError(('positive-dimensional solution',basis))
                params = [-Fraction(e[3],e[i]) for i,e in enumerate(basis)]
                p = tuple(sorted(zip((0,1,0,*params), h)))
                inside, aligned = shape(p)
                counts[inside,aligned] += 1
                survivors.append((heights,double,tuple(params),inside,aligned))
                if inside >= 2 and aligned < 4:
                    raise AssertionError(p)
    assert counts == {(1,3):4,(2,4):1}
    assert len(survivors) == 5 and all(h==(0,1,2,3,4) and d==2 for h,d,*_ in survivors)
    return sorted(survivors)


if __name__ == '__main__':
    print('zero simple directions: boundary size -> complete paths', sorted(check_none().items()))
    print('one narrow simple direction: normalized solutions')
    for t, z, p, i, maxline in check_one():
        print(t,z,tuple(map(str,p)),i,maxline)
    print('two narrow simple directions: interior count -> admissible encodings',sorted(check_multiple().items()))
