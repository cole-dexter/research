"""Independent convex hull calculations using the signs of integer determinants."""

from itertools import product


def turn(a, b, p):
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def hull(S):
    P = sorted(S)

    def half(it):
        h = []
        for p in it:
            while len(h) >= 2 and turn(h[-2], h[-1], p) <= 0:
                h.pop()
            h.append(p)
        return h[:-1]

    return half(P) + half(reversed(P))


def borders(S, grid=False):
    h = hull(S)
    assert len(h) >= 3
    es = list(zip(h, h[1:] + h[:1]))
    inside = set()
    edge = set()
    coords = (
        product(
            range(min(x for x, y in S), 1 + max(x for x, y in S)),
            range(max(y for x, y in S) + 1),
        )
        if grid
        else S
    )
    for p in coords:
        m = min(turn(a, b, p) for a, b in es)
        if m == 0:
            edge.add(p)
        if m > 0:
            inside.add(p)
    return inside, edge


def row(S):
    m = [0] * 12
    for x, y in S:
        m[y] |= 1 << x
    return m


def T(S):
    return len(S) + len(borders(S)[0]) - 2


def union(A, B):
    return {(x + u, y + v) for x, y in A for u, v in B}
