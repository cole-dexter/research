"""Exact arithmetic for the four-qutrit one-check parity decomposition."""

from itertools import product
from collections import Counter, defaultdict


def diff(x, y):
    return tuple((b - a) % 3 for a, b in zip(x, y))


def sector(x, y):
    return tuple((i, a, b) for i, (a, b) in enumerate(zip(x, y)) if a != b)


def weight(x):
    return sum(a != 0 for a in x)


def verify_nonsingular_syndromes():
    rows = [x for x in product(range(3), repeat=4) if sum(x) % 3 == 0]
    for syn in [1, 2]:
        cols = [y for y in product(range(3), repeat=4) if sum(y) % 3 == syn]
        S = defaultdict(list)
        for x in rows:
            for y in cols:
                S[sector(x, y)].append((x, y))
        crossed = Counter()
        diagonals = set()
        for i in range(4):
            for a in range(3):
                ss = [x for x in rows if x[i] == a]
                cs = [
                    tuple((b + (syn if j == i else 0)) % 3 for j, b in enumerate(x))
                    for x in ss
                ]
                assert len(ss) == len(set(cs)) == 9
                l = defaultdict(list)
                for x in ss:
                    v = [x[j] for j in range(4) if j != i]
                    l[(v[0] - v[1]) % 3].append(x)
                assert sorted(map(len, l.values())) == [3, 3, 3]
                for j, x in enumerate(ss):
                    diagonals.add((x, cs[j]))
                    for k, u in enumerate(ss):
                        if j == k:
                            continue
                        assert (weight(diff(x, u)) == 3) == any(
                            x in L and u in L for L in l.values()
                        )
                        pos = (x, cs[k])
                        crossed[pos] += 1
                        assert len(S[sector(*pos)]) == 1
        for p, k in crossed.items():
            d = diff(*p)
            assert k == d.count(syn)
            assert 4 * k <= 2 ** weight(d)
        for sec, elems in S.items():
            if len(sec) == 1:
                assert len(elems) == 9 and all(p in diagonals for p in elems)
            elif len(sec) == 2:
                assert len(elems) == 3
                assert all(
                    weight(diff(x, u)) % 2 == 0 for x, _ in elems for u, _ in elems
                )
            else:
                assert len(elems) == 1
        print(
            "syndrome",
            syn,
            "negative-capable blocks",
            len(diagonals) // 9,
            "crossed cells",
            len(crossed),
            "counts by weight and uses",
            sorted(Counter((weight(diff(*p)), k) for p, k in crossed.items()).items()),
        )


def pinching_obstruction():
    W = list(product(range(3), repeat=6))
    for syn in [0, 1, 2]:
        h = {}
        for w in W:
            x = w[:3] + ((syn - sum(w[:3])) % 3,)
            y = w[3:] + (0,)
            h[w] = sum(
                (-1) ** z * 2 ** (4 - z)
                for j in range(3)
                for z in [sum(a == 0 and (b + j) % 3 == 0 for a, b in zip(x, y))]
            )
        Y = {
            w: (36 if syn == 0 else 9) if h[w] < 0 else (1 if syn == 0 else 2)
            for w in W
            if h[w] <= 0
        }

        def eval_at(s):
            return sum(
                x * h[tuple((a + b) % 3 for a, b in zip(w, s))] for w, x in Y.items()
            )

        assert eval_at((0,) * 6) == -5184
        vals = [eval_at(s) for s in W[1:]]
        assert min(vals) == 2592
        print(
            "pinching syndrome",
            syn,
            "base",
            -5184,
            "off-identity minimum",
            min(vals),
            "off-identity checks",
            len(vals),
        )


if __name__ == "__main__":
    verify_nonsingular_syndromes()
    pinching_obstruction()
