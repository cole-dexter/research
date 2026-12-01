from itertools import product
from collections import Counter

H = [v for v in product(range(3), repeat=4) if sum(v) % 3 == 0]


def good(a, b):
    return sum(len({0, x, y}) == 3 for x, y in zip(a, b)) % 2 == 0


N = {i: {j for j in range(1, 27) if j != i and good(H[i], H[j])} for i in range(1, 27)}


def bron(R, P, X):
    if not P and not X:
        yield tuple(sorted({0} | R))
        return
    u = max(P | X, key=lambda k: len(P & N[k]))
    for v in list(P - N[u]):
        yield from bron(R | {v}, P & N[v], X & N[v])
        P.remove(v)
        X.add(v)


B = list(bron(set(), set(range(1, 27)), set()))
print(Counter(map(len, B)), [H[i] for i in max(B, key=len)])

assert Counter(map(len, B)) == {5: 50, 6: 18, 7: 7, 9: 3}
pair_planes = {
    tuple(i for i, w in enumerate(H) if (w[0] + w[q]) % 3 == 0) for q in (1, 2, 3)
}
assert {b for b in B if len(b) == 9} == pair_planes
