"""Exact finite checks of the all-copy four-coordinate-row proof.

Run python3 four_all_check.py.  The site-pattern sweep is a test of the
combinatorial split. The theorem for all copy counts follows by induction.
"""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product


def restricted_growth_words(n):
    if n == 0:
        yield ()
        return
    for word in restricted_growth_words(n - 1):
        for letter in range(max(word, default=-1) + 2):
            yield word + (letter,)


def check_pattern(sites):
    rows = list(zip(*sites))
    if len(set(rows)) < 4:
        return "fewer than four rows"
    exceptional = []
    for i, j in permutations(range(4), 2):
        delta = [t for t, site in enumerate(sites) if site[i] != site[j]]
        for k in range(4):
            if i != k and all(sites[t][k] == sites[t][i] for t in delta):
                exceptional.append((i, j, k))
    if not exceptional:
        return "all matched cross cells are singletons"
    for i, j, k in exceptional:
        assert len({i, j, k}) == 3
        fourth = next(a for a in range(4) if a not in (i, j, k))
        types = []
        for site in sites:
            labels = (site[j], site[k], site[fourth])
            assert len(set(labels)) == 3 and site[i] in labels[:2]
            types.append(tuple(labels.index(a) for a in site))
        if len(sites) >= 3:
            assert len(set(types)) <= 2 and len(set(types)) < len(types)
    return "two repeated coordinate types"


def check_pauli_decomposition():
    # For each Pauli eigenspace give the exact integer Gaussian matrix 2P.
    paulis = [((0, 1), (1, 0)), ((0, -1j), (1j, 0)), ((1, 0), (0, -1))]
    for a, b, c, d in product(range(2), repeat=4):
        value = 0
        for sigma in paulis:
            for pm in (-1, 1):
                p2 = (a == c) + pm * sigma[a][c]
                q2 = (b == d) - pm * sigma[b][d].conjugate()
                value += p2 * q2
        target = 2 * ((a, b) == (c, d)) - int(a == b and c == d)
        assert value == 4 * target


def check_equal_pair_compression():
    # Mixed dimensions 4 and 5 deliberately include unmatched Bob levels.
    alice = range(3)
    bob = list(product(range(4), range(5)))
    for a, c in product(alice, repeat=2):
        for u in bob:
            for v in bob:
                direct = 1
                for b, d in zip(u, v):
                    direct *= 2 * ((a, b) == (c, d)) - int(a == b and c == d)
                if u[0] == u[1] and v[0] == v[1] and u[0] < 3 and v[0] < 3:
                    b, d = u[0], v[0]
                    # Discrete phase averaging keeps coefficient iff both
                    # monomials have equal exponent at every symbol mod 3.
                    twirl = int(
                        all(
                            ((a == i) - (b == i) - (c == i) + (d == i)) % 3 == 0
                            for i in range(3)
                        )
                    )
                    form = twirl + 3 * int((a, b) == (c, d) and a != b)
                else:
                    form = 2 ** sum(b != a for b in u) if a == c and u == v else 0
                assert direct == form


if __name__ == "__main__":
    check_pauli_decomposition()
    check_equal_pair_compression()
    patterns = [p for p in restricted_growth_words(4) if len(set(p)) >= 3]
    assert len(patterns) == 7
    for copies in (2, 3, 4, 5, 6, 8, 12):
        counts = Counter(
            check_pattern(s) for s in combinations_with_replacement(patterns, copies)
        )
        print(copies, dict(counts))
