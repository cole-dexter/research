"""Exact projection, physical sumset and growth checks. Python 3 standard library."""
from collections import Counter
from itertools import product
from math import gcd
from random import Random


def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def hull(points):
    def chain(ordered):
        result = []
        for z in ordered:
            while len(result) >= 2 and cross(result[-2], result[-1], z) <= 0:
                result.pop()
            result.append(z)
        return result[:-1]
    ordered = sorted(points)
    return chain(ordered) + chain(reversed(ordered))


def tau(points):
    poly = hull(points)
    if len(poly) < 3:
        return 0
    edges = list(zip(poly, poly[1:]+poly[:1]))
    inside = sum(all(cross(a,b,z) > 0 for a,b in edges) for z in points)
    return len(points) + inside - 2


def sumset(A, B):
    return {(x+z, y+w) for x,y in A for z,w in B}


def profile(levels, d):
    ordered = sorted(set(levels))
    masses2 = Counter()
    for j in ordered:
        masses2[j % d] += 2
    masses2[ordered[0] % d] -= 1
    masses2[ordered[-1] % d] -= 1
    width = len(ordered)-1
    excess = sum(min(y-x, d+1)-1 for x,y in zip(ordered,ordered[1:]))
    return width, excess, masses2


def check_profiles(X, Y, d, c):
    r, ex, rx = profile(X, d)
    s, ey, sy = profile(Y, d)
    p = len(rx)
    assert {c*i % d for i in rx} == set(sy)
    mixed4 = sum(v * sy[c*i % d] for i,v in rx.items())
    cov4 = d*mixed4 - 4*r*s
    assert cov4 <= 4*min(s*(ex+d), r*(ey+d), 2*d*(ex+d)*(ey+d))
    if p < d:
        assert ex >= r//d and ey >= s//d
    if r >= 40*d**3 and s >= 40*d**3 and (ex or ey):
        assert 2*cov4 <= 5*(s*ex+r*ey)
    return r, s, ex, ey, p, mixed4


def physical_checks():
    rng = Random(12022149)
    count = 0
    for d in range(1,10):
        for c in range(d):
            if gcd(c,d) != 1:
                continue
            grid = [(x,y) for x,y in product(range(3*d+3),repeat=2)
                    if (y-c*x) % d == 0]
            for _ in range(8):
                A = set(rng.sample(grid,rng.randint(4,min(38,len(grid)))))
                T = tau(A)
                if T == 0:
                    continue
                X, Y = zip(*A)
                r, s, ex, ey, p, mixed4 = check_profiles(X,Y,d,c)
                assert 2*T <= mixed4
                D = {(x,y) for x,y in product(range(d+1),repeat=2) if (y-c*x)%d == 0}
                AD = sumset(A,D)
                assert len({x for x,y in AD}) - 1 == r+d+ex
                assert len({y for x,y in AD}) - 1 == s+d+ey
                h, k = rng.randint(1,4), rng.randint(1,4)
                B = {(x,y) for x,y in product(range(k*d+1),range(h*d+1))
                     if (y-c*x)%d == 0}
                corner_grid = {(i*d,j*d) for i,j in product(range(k),range(h))}
                assert sumset(D,corner_grid) == B and tau(B) == 2*d*h*k
                delta = tau(sumset(A,B)) - T - 2*d*h*k
                lower = h*r + k*s + (h-1)*ex + (k-1)*ey - (d-p)
                assert delta >= 2*lower
                if p == d and d*mixed4 <= 4*r*s:
                    assert delta**2 >= 8*d*h*k*T
                count += 1
    return count


def triangle_example(H):
    # N=4H and side index 5. Row intervals avoid building a quadratic set.
    N, d, c = 4*H, 5, 2
    X, Y = {1,5*N+1}, {2,5*N+2}
    interior = 0
    for y in range(3,5*N+2):
        if y % 5 == 0:
            continue
        # 1<x, x+y<5N+3, 2x=y modulo five.
        x0 = 2 + ((3*y-2)%5)
        max_x = 5*N+2-y
        if x0 <= max_x:
            interior += (max_x-x0)//5+1
            Y.add(y)
    for x in range(2,5*N+1):
        if x%5 and 3 + ((2*x-3)%5) <= 5*N+2-x:
            X.add(x)
    r, s, ex, ey, p, mixed4 = check_profiles(X,Y,d,c)
    T = 2*interior+1  # Three noncollinear vertices, all other sites interior.
    assert 2*T <= mixed4
    assert p == 4 and d*mixed4 > 4*r*s
    assert H >= 3 and min(r,s) >= 40*d**3
    lower = H*(r+s)+(H-1)*(ex+ey)-(d-p)
    assert lower**2 >= 2*d*H**2*T
    return T, 2*d*H**2, r, s, ex, ey


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions.')
    print(f'{physical_checks()} physical lattice-sum checks')
    print('Determinant-five example (T,t,r,s,E_x,E_y):', triangle_example(320))
