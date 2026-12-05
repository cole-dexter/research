"""Exact checks for the six-site projection criteria. Only the Python standard library is required."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm
from functools import reduce


def kernel(basis_rows, nvars):
    rows = [[Fraction(d) for d in row] for row in basis_rows]
    pivots = []
    for col in range(nvars):
        pos = len(pivots)
        idx = next((i for i in range(pos, len(rows)) if rows[i][col]), None)
        if idx is None:
            continue
        rows[pos], rows[idx] = rows[idx], rows[pos]
        div = rows[pos][col]
        rows[pos] = [x / div for x in rows[pos]]
        for i, row in enumerate(rows):
            if i != pos and row[col]:
                coeff = row[col]
                rows[i] = [x-coeff*y for x,y in zip(row, rows[pos])]
        pivots.append(col)
    free = [i for i in range(nvars) if i not in pivots]
    out = []
    for f in free:
        vec = [Fraction(0)] * nvars
        vec[f] = 1
        for i, c in enumerate(pivots):
            vec[c] = -rows[i][f]
        denom = lcm(*(Fraction(t).denominator for t in vec))
        ivec = [int(denom*t) for t in vec]
        g = reduce(gcd, ivec)
        out.append(tuple(t//g for t in ivec))
    return out


def check_patterns():
    histogram, rays = Counter(), set()
    for ordered in combinations_with_replacement(range(4), 5):
        row_start = ordered[::-1]
        if row_start[0] == 0:
            continue
        labels = defaultdict(list)
        for i in range(5):
            for j in range(3):
                coords = tuple(int(t < i) for t in range(4)) + tuple(int(t < j) for t in range(2))
                labels[i+j+int(j >= row_start[i])].append(coords)
        eqs = [tuple(x-y for x,y in zip(vec,group[0]))
               for group in labels.values() for vec in group[1:]]
        ns = kernel(eqs, 6)
        histogram[len(ns)] += 1
        for ray in ns:
            assert min(ray) > 0 and sum(ray[:4]) <= 5
            rays.add(ray)
    assert histogram == {0:18,1:37}
    assert rays == {
        (1,1,1,1,1,1), (1,1,1,1,1,2), (1,1,1,1,2,1),
        (1,1,1,2,1,1), (1,1,1,2,1,2), (1,1,2,1,1,1),
        (1,2,1,1,1,1), (2,1,1,1,1,1), (2,1,1,1,2,1),
    }
    return histogram


def profiles(max_budget, costs):
    f = [0]
    for g in range(1, max_budget+1):
        choices = [f[-1]]
        for u in range(1, g):
            tail = g - costs[min(u, len(costs))-1]
            if u <= tail:
                choices.append(u + f[tail])
        f.append(max(choices))
    return f


def check_scalar():
    f = profiles(300, [4,5,6])
    assert f[:9] == [0,0,0,0,0,1,1,2,2]
    assert all(f[g] == (g*g-6*g+17)//12 for g in range(2,len(f)))
    r = lambda g: (g*g-6*g+17)%12
    assert [r(b)+r(b+5) for b in range(6)] == [5,5,9,17,17,9]
    for k in range(5, 32):
        h = 2*k-5
        for g,n in enumerate(profiles(180, [k-2,h,3*k-9])):
            if n >= 2:
                assert g >= h+2 and 2*h*n <= 2*h+g*(g-h)
            if n >= 3:
                assert g >= 3*k-6


def check_example():
    points = ((0,0),(0,1),(1,1),(2,1),(2,2),(3,1))
    hull = ((0,0),(3,1),(2,2),(0,1))
    def det(a,b):
        return a[0]*b[1]-a[1]*b[0]
    def sub(a,b):
        return a[0]-b[0], a[1]-b[1]
    area2 = sum(det(x,y) for x,y in zip(hull,hull[1:]+hull[:1]))
    assert area2 == 6
    for p in set(points)-set(hull):
        assert all(det(sub(b,a),sub(p,a)) > 0 for a,b in zip(hull,hull[1:]+hull[:1]))
    slopes = {}
    for a,b in combinations(points,2):
        dx,dy = sub(b,a)
        g = gcd(dx,dy)
        v = dx//g,dy//g
        vals = [det(v,p) for p in points]
        heights = sorted(t-min(vals) for t in vals)
        slopes[v] = len(set(heights))
        if slopes[v] == 5:
            assert set(heights) == set(range(5)) and (heights.count(0)==2 or heights.count(4)==2)
    assert slopes == {(0,1):4,(1,1):4,(2,1):4,(3,1):5,(1,0):3,(1,-1):5}


if __name__ == '__main__':
    print('5-by-3 rank pattern nullities:',dict(check_patterns()))
    check_scalar()
    print('Six-site budget through 300 and Sidon budgets through k=31, g=180 passed.')
    check_example()
    print('All six slopes and the normalized area of the obstruction passed.')
