"""Direct, deterministic checks of the unnormalized four-copy Werner form.

Run python3 parity_direct.py.  A local matrix element of 2I-|Ω><Ω| has
Kronecker-delta formula 2 δ_{a,c} δ_{b,d} − δ_{a,b} δ_{c,d}.
No eigenvalue routines or floating point are used.
"""

from collections import Counter
from itertools import product
from math import prod
from random import Random

words = list(product(range(3), repeat=4))
rows = [w for w in words if sum(w) % 3 == 0]


def exact_gram(xy, uv):
    x, y = xy
    u, v = uv
    return prod(
        2 * ((a, b) == (c, d)) - int(a == b and c == d)
        for a, b, c, d in zip(x, y, u, v)
    )


def check(syndrome):
    cols = [w for w in words if sum(w) % 3 == syndrome]
    cells = list(product(rows, cols))
    sectors = {}
    for xy in cells:
        key = tuple((j, a, b) for j, (a, b) in enumerate(zip(*xy)) if a != b)
        sectors.setdefault(key, []).append(xy)
    # Build the full Gram matrix sparsity pattern from the factor definition.
    gram = {(p, q): g for p in cells for q in cells if (g := exact_gram(p, q))}
    rebuilt = {}
    for key, sector in sectors.items():
        for p in sector:
            for q in sector:
                distance = sum(a != b for a, b in zip(p[0], q[0]))
                rebuilt[p, q] = 2 ** len(key) * (-1) ** distance
    assert gram == rebuilt
    if syndrome == 0:
        support = [((a, a, a, 0), (a, a, a, 0)) for a in range(3)]
        assert sum(gram[p, q] for p in support for q in support) == -3
        print("equal syndrome: 729 cells, three-entry rank-3 direction has value -3")
        return
    loc = {w: i for i, w in enumerate(rows)}
    col = {w: i for i, w in enumerate(cols)}
    rng = Random(1281 + syndrome)
    for _ in range(6):
        left = [[rng.randrange(-3, 4) for _ in range(2)] for w in rows]
        right = [[rng.randrange(-3, 4) for _ in range(2)] for w in cols]
        coeff = {
            (x, y): sum(a * b for a, b in zip(left[loc[x]], right[col[y]]))
            for x, y in cells
        }
        direct = sum(g * coeff[p] * coeff[q] for (p, q), g in gram.items())
        assert direct >= 0
    print(
        "syndrome",
        syndrome,
        "exact entries compared",
        len(cells) ** 2,
        "nonzeros",
        len(gram),
        "block sizes",
        dict(Counter(map(len, sectors.values()))),
    )


if __name__ == "__main__":
    for s in range(3):
        check(s)
