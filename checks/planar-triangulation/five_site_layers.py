#!/usr/bin/env python3
"""Exact spot checks for the fiber argument and the sharp budget recurrence."""
from collections import defaultdict
from itertools import combinations, product


def envelope(g):
    return (g * g - 5 * g + 14) // 10


def required(u):
    return 3 if u == 1 else 4 if u == 2 else 5


def check_budgets(upper=1000):
    maximum = [0]
    for g in range(1, upper + 1):
        choices = [maximum[-1]]
        for size in range(1, g):
            tail = g - required(size)
            if size <= tail:
                choices.append(size + maximum[tail])
        maximum.append(max(choices))
        assert maximum[-1] <= envelope(g)
        if g >= 2:
            assert maximum[-1] == envelope(g)
    assert maximum[:9] == [0, 0, 0, 0, 1, 1, 2, 2, 3]
    return upper


def sumset(x, y):
    return {(a + c, b + d) for a, b in x for c, d in y}


def fibers(points):
    fiber = defaultdict(set)
    for u, t in points:
        fiber[t].add(u)
    return fiber


def compressed(points):
    return {(u, t) for t, us in fibers(points).items() for u in range(len(us))}


def in_direction(points, direction):
    a, b = direction
    return {(a * x + b * y, a * y - b * x) for x, y in points}


def check_configuration(source, summand, direction):
    x, b = (in_direction(points, direction) for points in (source, summand))
    y = sumset(x, b)
    xs, bs = compressed(x), compressed(b)
    ys = sumset(xs, bs)
    assert len(xs) == len(x)
    assert len(ys) <= len(y)
    bf = fibers(bs)
    assert sorted(map(len, bf.values())) == [1, 1, 1, 2]
    t0, = (t for t, sites in bf.items() if len(sites) == 2)
    heights = set(bf)
    last_layer = max(u for u, t in xs)
    sizes, charges = [], []
    old = set()
    for j in range(last_layer + 2):
        current = {t for u, t in xs if u == j}
        output = {t for u, t in ys if u == j}
        assert output == ({t + h for t in current for h in heights}
                          | {t + t0 for t in old})
        size, charge = len(current), len(output) - len(current)
        if size:
            assert charge >= required(size)
        sizes.append(size)
        charges.append(charge)
        old = current
    for j, size in enumerate(sizes):
        assert sum(charges[j + 1:]) >= size
    assert sum(sizes) == len(source)
    assert sum(charges) == len(ys) - len(source)
    assert len(source) <= envelope(sum(charges)) <= envelope(len(y) - len(x))


def check_geometry():
    summands = [
        ({(0, 0), (1, 0), (2, 5), (1, 1), (1, 2)}, (1, 0)),
        ({(0, 0), (4, 0), (0, 4), (1, 2), (2, 1)}, (1, 2)),
    ]
    domain = list(product(range(3), repeat=2))
    count = 0
    for summand, direction in summands:
        for length in range(1, len(domain) + 1):
            for subset in combinations(domain, length):
                check_configuration(set(subset), summand, direction)
                count += 1
    return count


def check_dilations(last=20):
    b = {(0, 0), (1, 0), (2, 5), (1, 1), (1, 2)}
    for k in range(last + 1):
        # Three directed supporting inequalities of k conv(B).
        sites = {(x, y) for x in range(2 * k + 1) for y in range(5 * k + 1)
                 if 2 * y <= 5 * x and y >= 5 * (x - k)}
        g = len(sumset(sites, b)) - len(sites)
        assert g == 5 * k + 4
        assert len(sites) == (5 * k * k + 3 * k + 2) // 2 == envelope(g)
        check_configuration(sites, b, (1, 0))
    return last + 1


if __name__ == '__main__':
    print(f"Exact recurrence through budget {check_budgets()}")
    print(f"Compression and layer identities on {check_geometry()} input/summand pairs")
    print(f"Sharp determinant-five lattice dilations checked: {check_dilations()}")
