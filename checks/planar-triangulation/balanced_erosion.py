"""Exact integer replay for the balanced saturated-polygon note."""
from math import gcd


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def sub(u, v):
    return u[0] - v[0], u[1] - v[1]


def hull(points):
    points = sorted(set(points))

    def half(ordered):
        vertices = []
        for v in ordered:
            while len(vertices) >= 2 and det(sub(vertices[-1], vertices[-2]), sub(v, vertices[-2])) <= 0:
                vertices.pop()
            vertices.append(v)
        return vertices[:-1]

    return half(points) + half(reversed(points))


def edges(poly):
    return [(a, sub(poly[(i + 1) % len(poly)], a)) for i, a in enumerate(poly)]


def data(poly):
    area2 = sum(det(a, edge) for a, edge in edges(poly))
    border = sum(gcd(*edge) for _, edge in edges(poly))
    return area2, border, (area2 + border) // 2 + 1


def columns(poly):
    xs, ys = zip(*poly)
    out = {}
    for x in range(min(xs), max(xs) + 1):
        lower, upper = min(ys), max(ys)
        for (ax, ay), (dx, dy) in edges(poly):
            rhs = dy * (x - ax) + dx * ay
            if dx > 0:
                lower = max(lower, -((-rhs) // dx))
            elif dx < 0:
                upper = min(upper, rhs // dx)
            elif rhs > 0:
                upper = lower - 1
                break
        if lower <= upper:
            out[x] = lower, upper
    return out


def shifts(P, Q):
    px, py = zip(*P)
    qx, qy = zip(*Q)
    possible = set()
    tests = edges(P)
    for dx in range(min(px) - min(qx), max(px) - max(qx) + 1):
        for dy in range(min(py) - min(qy), max(py) - max(qy) + 1):
            if all(det(e, (x + dx - ax, y + dy - ay)) >= 0
                   for x, y in Q for (ax, ay), e in tests):
                possible.add((dx, dy))
    return possible


def check(N):
    P = hull([(0, 0), (2 * N, 1), (N, N * N + 2)])
    Q = hull([(1, 1), (2, 2 * N - 3), (N, N * N - 1),
              (2 * N - 2, 2 * N - 2), (2 * N - 1, 2)])
    T, a, n = data(P)
    t, b, m = data(Q)
    require(len(P) == 3 and len(Q) == 5, 'hull vertices')
    require((T, t, a, b) == (2 * N**3 + 3 * N, 2 * N**3 - 17 * N + 18, 3, 5),
            'area and boundary')
    require(n - m == 10 * (N - 1), 'cardinality difference')
    E = shifts(P, Q)
    require(E == {(0, dy) for dy in range(4)}, 'feasible translations')
    L = n + m - 3 - len(E)
    deficit = L**2 - T * t
    require(deficit == -4 * N**3 + 100 * N**2 - 166 * N + 64, 'erosion criterion')
    geom = hull([(x + u, y + v) for x, y in P for u, v in Q])
    target = columns(geom)
    summands = {}
    Pcols, Qcols = columns(P), columns(Q)
    for x, (lo, hi) in Pcols.items():
        for u, (bot, top) in Qcols.items():
            summands.setdefault(x + u, []).append((lo + bot, hi + top))
    require(set(target) == set(summands), 'sum columns')
    for x, intervals in summands.items():
        intervals.sort()
        first, last = intervals[0]
        for start, stop in intervals[1:]:
            require(start <= last + 1, 'gap in actual sum')
            last = max(last, stop)
        require((first, last) == target[x], 'missing lattice sites in a geometric column')
    return n, m, L, deficit


if __name__ == '__main__':
    cases = {N: check(N) for N in range(5, 102, 2)}
    first = min(N for N, entry in cases.items() if entry[-1] < 0)
    require(first == 25, 'first odd parameter with negative squared surplus')
    print(f'{len(cases)} polygon pairs checked; every actual sum was saturated')
    print(f'first odd erosion failure at N={first}')
    n, m, left, gap = cases[31]
    print(f'N=31: n={n}, m={m}, L={left}, L²−Tt={gap}')
