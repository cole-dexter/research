"""Tangent rank on the explicitly phase-deformed, balanced qutrit codes."""

from itertools import product
from segre17 import rank

words = list(product(range(3), repeat=4))
D = {w for w in words if sum(w) % 3 == 0}
g = (1, 1, 2, 2)


def coset(w):
    return min(tuple((x + k * y) % 3 for x, y in zip(w, g)) for k in range(3))


reps = sorted({coset(w) for w in D})
z = (2, 5, 11, 13, 19, 23, 31, 37, 59)
coeff = {w: z[reps.index(coset(w))] for w in D}
ops = [(s, a, b) for s in range(4) for a in range(3) for b in range(3) if a != b]
rows = [
    [coeff.get(w[:s] + (b,) + w[s + 1 :], 0) if w[s] == a else 0 for s, a, b in ops]
    for w in words
    if w not in D
]
r = rank(rows)
print(
    f"outside parity support: {len(rows)} coordinates, {len(ops)} single-site matrix units, rank mod 101: {r}"
)
if r != 24:
    raise SystemExit(1)
