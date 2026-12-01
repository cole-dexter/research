"""Exact checks for four signed embeddings of the three-qutrit singlet.

Run with Python 3.10+. Only the Python standard library is used.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb

SITES = tuple(range(4))
WORDS = list(product(range(3), repeat=4))


def singlet_frame(site):
    columns = [dict() for _ in range(3)]
    for word in WORDS:
        rest = word[:site] + word[site + 1:]
        if len(set(rest)) == 3:
            inversions = sum(a > b for a, b in combinations(rest, 2))
            columns[word[site]][word] = (-1) ** (site + inversions)
    return columns


def dot(x, y):
    return sum(value * y.get(i, 0) for i, value in x.items())


def pencil(frames, coefficients):
    entries = defaultdict(int)
    for coefficient, frame in zip(coefficients, frames):
        for column in frame:
            for row, left in column.items():
                for col, right in column.items():
                    entries[row, col] += coefficient * left * right
    return {key: val for key, val in entries.items() if val}


def partial_trace(matrix, sites):
    result = defaultdict(int)
    for (row, col), value in matrix.items():
        if all(row[j] == col[j] for j in sites):
            row_key = tuple(a for i, a in enumerate(row) if i not in sites)
            col_key = tuple(a for i, a in enumerate(col) if i not in sites)
            result[row_key, col_key] += value
    return {key: val for key, val in result.items() if val}


def bell_masses(real, imaginary):
    moments = []
    for t in range(5):
        total = 0
        for sites in combinations(SITES, t):
            for matrix in (real, imaginary):
                total += sum(v * v for v in partial_trace(matrix, sites).values())
        moments.append(Fraction(total, 3 ** t))
    mass = list(moments)
    for j in reversed(SITES):
        mass[j] -= sum(comb(k, j) * mass[k] for k in range(j + 1, 5))
    return moments, mass


def rank(matrix):
    """Exact sparse row elimination for a dictionary keyed by (row, column)."""
    rows = defaultdict(dict)
    for (row, col), value in matrix.items():
        if value:
            rows[row][col] = Fraction(value)
    basis = {}
    for row in rows.values():
        while row:
            pivot = min(row)
            coeff = row[pivot]
            if pivot not in basis:
                basis[pivot] = {col: value / coeff for col, value in row.items()}
                break
            for col, value in basis[pivot].items():
                remainder = row.get(col, 0) - coeff * value
                if remainder:
                    row[col] = remainder
                else:
                    row.pop(col, None)
    return len(basis)


def square(matrix):
    rows = defaultdict(list)
    for (i, j), value in matrix.items():
        rows[i].append((j, value))
    result = defaultdict(int)
    for (i, k), left in matrix.items():
        for j, right in rows[k]:
            result[i, j] += left * right
    return result


def eigen_multiplicity(matrix, eigenvalue):
    shifted = dict(matrix)
    for word in WORDS:
        shifted[word, word] = shifted.get((word, word), 0) - eigenvalue
    return len(WORDS) - rank(shifted)


def physical_cut_rank(matrix, sites):
    indices = tuple(sites) + tuple(4 + s for s in sites)
    other = tuple(a for a in range(8) if a not in indices)
    entries = {}
    for (row, col), value in matrix.items():
        word = row + col
        key = tuple(word[i] for i in indices), tuple(word[i] for i in other)
        entries[key] = value
    return rank(entries)


def verify_weights(frames, real, imag=(0, 0, 0, 0)):
    a, b = pencil(frames, real), pencil(frames, imag)
    moments, weights = bell_masses(a, b)
    s = sum(x * x + y * y for x, y in zip(real, imag))
    t2 = sum(real) ** 2 + sum(imag) ** 2
    assert weights == [0, 80 * s, 16 * s + 8 * t2, 0, 4 * t2]
    denominator = sum(weights[j] / (1 - Fraction(-1, 2) ** j) for j in range(1, 5))
    assert denominator == Fraction(224, 15) * (5 * s + t2)
    return a, moments, weights, denominator


def invariant_score_table(frames):
    """Check the complete physical Gram table on the 3-by-3 multiplicity space."""
    signs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    # Each signed sum is sqrt(32) times an isometry.
    columns = [[{
        w: sum(signs[i][a] * frames[i][k].get(w, 0) for i in SITES)
        for w in WORDS
    } for k in range(3)] for a in range(3)]
    indices = list(product(range(3), repeat=2))
    traces = {}
    for a, b in indices:
        matrix = defaultdict(int)
        for k in range(3):
            left = columns[a][k]
            right = columns[b][k]
            for i, lval in left.items():
                if lval:
                    for j, rval in right.items():
                        if rval:
                            matrix[i, j] += lval * rval
        traces[a, b] = {
            sites: partial_trace(matrix, sites)
            for k in range(1, 5) for sites in combinations(SITES, k)
        }

    for (a, b), (c, d) in product(indices, repeat=2):
        # I - H^tensor4 removes the empty-subset term in the expansion.
        value = sum(
            -Fraction(-1, 2) ** len(sites) * dot(left, traces[c, d][sites])
            for sites, left in traces[a, b].items()
        )
        value *= Fraction(16, 32 ** 2)
        assert value == (
            39 * (a == c and b == d) + 18 * (a == b and c == d)
            + 27 * (a == d and b == c) - 63 * (a == b == c == d)
        )
    print("Global SU(3) three-dimensional irrep: all 81 physical coefficients verified")
    print("Sharp global SU(3)-invariant score:", Fraction(2, 9) * Fraction(63, 16))


def main():
    frames = [singlet_frame(site) for site in SITES]
    for i, j, a, b in product(SITES, SITES, range(3), range(3)):
        assert dot(frames[i][a], frames[j][b]) == (8 * (i == j) - 2) * (a == b)

    invariant_score_table(frames)

    # Diagonal and pair polarizations determine the entire quadratic form.
    for i in SITES:
        ei = tuple(int(s == i) for s in SITES)
        verify_weights(frames, ei)
        for j in range(i):
            ej = tuple(int(s == j) for s in SITES)
            verify_weights(frames, tuple(x + y for x, y in zip(ei, ej)))
            verify_weights(frames, ei, ej)

    matrix, moments, masses, denominator = verify_weights(frames, (1, 1, -1, -1))
    assert [eigen_multiplicity(matrix, a) for a in (-8, 0, 8)] == [3, 75, 3]
    assert moments == [384, 448, 64, 0, 0]
    assert 128 / denominator == Fraction(3, 7)
    print("Rank-six Bell masses:", *masses, " dual score:", 128 / denominator)

    # Y is Hermitian. Its square is 64 times both support projectors.
    support = square(matrix)
    for k, expected in [(1, 3), (2, 9), (3, 17)]:
        for keep in combinations(SITES, k):
            assert rank(partial_trace(support, set(SITES) - set(keep))) == expected
    cuts = [(0,), (1,), (2,), (3,), (0, 1), (0, 2), (0, 3)]
    ranks = [physical_cut_rank(matrix, cut) for cut in cuts]
    assert ranks == [9, 9, 9, 9, 18, 16, 16]
    print("Operator Schmidt ranks on the seven cuts:", *ranks)
    print("Support marginal ranks by number of retained sites: 3 9 17")

    maximizer, _, _, denominator = verify_weights(frames, (23, -1, -1, -1))
    assert [eigen_multiplicity(maximizer, a) for a in (-8, 0, 136)] == [6, 72, 3]
    score = 2 * 136 ** 2 / denominator
    assert score == Fraction(17, 21)
    print("Sharp family maximizer (23,-1,-1,-1):", score)


if __name__ == "__main__":
    main()
