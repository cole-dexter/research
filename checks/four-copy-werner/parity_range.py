from itertools import product
from collections import Counter

H = [v for v in product(range(3), repeat=4) if sum(v) % 3 == 0]


def dist(a, b):
    return sum(u != v for u, v in zip(a, b))


def mask(q):
    return sum(1 << i for i in q)


N = [mask(j for j, b in enumerate(H) if dist(a, b) == 2) for a in H]


def cliques(U, c):
    if not U:
        yield c
        return
    while U:
        b = U & -U
        j = b.bit_length() - 1
        U ^= b
        yield from cliques(U & N[j], c | b)


C = list(cliques((1 << 27) - 1, 0))
C = [s for s in C if not any((s & ~n) == 0 for n in N)]
C = sorted(set(C))
print("maxcliques", len(C), Counter(s.bit_count() for s in C))
M = [
    w + (0,)
    for w in product(range(3), repeat=3)
    if sorted(Counter(w + (0,)).values()) != [1, 1, 2]
]
F = [[pow(2, sum(a * b for a, b in zip(x, w)) % 3, 7) for x in H] for w in M]


def modrank(mat):
    mat = [list(v) for v in mat]
    r = 0
    for i in range(len(mat[0])):
        j = next((j for j in range(r, len(mat)) if mat[j][i]), None)
        if j is None:
            continue
        mat[j], mat[r] = mat[r], mat[j]
        row = [x * pow(mat[r][i], -1, 7) % 7 for x in mat[r]]
        mat[r] = row
        for o in range(r + 1, len(mat)):
            a = mat[o][i]
            if a:
                mat[o] = [(x - a * y) % 7 for x, y in zip(mat[o], row)]
        r += 1
    return r


comb = sorted({a | b for a in C for b in C})
defects = []
for s in comb:
    cols = [i for i in range(27) if (s >> i) & 1]
    rank = modrank([[v[i] for i in cols] for v in F])
    if rank < len(cols):
        defects.append((s, rank))
print(
    "unions",
    len(comb),
    "exceptions",
    len(defects),
    "size",
    Counter((b.bit_count(), b.bit_count() - r) for b, r in defects),
)
assert Counter(s.bit_count() for s in C) == {3: 54, 4: 54}
assert len(comb) == 5886 and len(M) == 15 and not defects
