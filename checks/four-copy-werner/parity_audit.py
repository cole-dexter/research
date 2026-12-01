from collections import Counter
from itertools import combinations, product
from math import isqrt

V = [x for x in product(range(3), repeat=4) if sum(x) % 3 == 0]
N = len(V)


def distance(i, j):
    return sum(x != y for x, y in zip(V[i], V[j]))


def H(i, j):
    if i == j:
        return {(k, k): (-1) ** distance(i, k) for k in range(N)}
    ds = [n for n in range(4) if V[i][n] != V[j][n]]
    if len(ds) > 2:
        return {(i, j): 2 ** len(ds)}
    pairs = {}
    for k in range(N):
        if any(V[k][n] != V[i][n] for n in ds):
            continue
        z = tuple(V[j][n] if n in ds else V[k][n] for n in range(4))
        pairs[k, V.index(z)] = 4
    return pairs


table = {(i, j): H(i, j) for i, j in product(range(N), repeat=2)}
# Independent cross-check: trace out a subset of copies in the usual matrix units.
for (i, j), hh in table.items():
    alt = Counter()
    cd = [m for m in range(4) if V[i][m] == V[j][m]]
    for z in range(len(cd) + 1):
        for sites in combinations(cd, z):
            for vals in product(range(3), repeat=z):
                a, b = list(V[i]), list(V[j])
                for k, t in zip(sites, vals):
                    a[k] = b[k] = t
                if sum(a) % 3 or sum(b) % 3:
                    continue
                alt[V.index(tuple(a)), V.index(tuple(b))] += (-1) ** z * 2 ** (4 - z)
    assert alt == Counter(hh)
results = Counter()
for a, b in combinations(range(N), 2):
    sign = -((-1) ** distance(a, b))
    inds = (a, b)
    tangent = {p for p in table if a in p or b in p}
    for eps in (-1, 1):
        rows = {
            p: Counter({k: v for k, v in table[p].items() if k in tangent})
            for p in tangent
        }
        for m in set(range(N)) - set(inds):
            d = (-1) ** distance(a, m) + sign * (-1) ** distance(b, m)
            for j, scale in [(a, 1), (b, sign)]:
                rows[m, j][j, m] += eps * d * scale
                rows[j, m][m, j] += eps * d * scale
        distinct = set()
        ker = 0
        gap = 999
        for p, row in rows.items():
            block = tuple(sorted(k for k, v in row.items() if v))
            if block in distinct:
                continue
            distinct.add(block)
            assert all(
                tuple(sorted(k for k, v in rows[y].items() if v)) == block
                for y in block
            )
            if len(block) == 1:
                gap = min(gap, row[p])
                continue
            l, r = block
            x, y, z = rows[l][l], rows[l][r], rows[r][r]
            assert y == rows[r][l]
            disc = (x - z) ** 2 + 4 * y * y
            # A uniform gap at least one is proved by principal minors of M-I on nonsingular blocks.
            if x * z - y * y == 0:
                assert x + z >= 1
                ker += 1
                gap = min(gap, x + z)
            else:
                assert x >= 1 and z >= 1 and (x - 1) * (z - 1) - y * y >= 0
                gap = min(gap, (x + z - isqrt(disc) - (isqrt(disc) ** 2 < disc)) // 2)
        results[distance(a, b), eps, ker, gap] += 1
print(results)
