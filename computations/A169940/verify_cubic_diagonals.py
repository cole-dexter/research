"""Check the interpolation, the first valid degree, and the last exception of each cubic.

Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.
Pass the compiled first_maximum executable as the only argument.
"""
from math import comb
from pathlib import Path
from subprocess import check_output
import sys

from orbit_counts import diagonal_count


# (deficit, parity): binomial-basis coefficients and first m.
FORMULAS = {
    (6, 0): ((29, 5, -23, 27), 9),
    (6, 1): ((-8, -20, 14, 27), 11),
    (7, 0): ((417, -125, -33, 65), 16),
    (7, 1): ((240, -70, -18, 38), 11),
}


def direct_small(n):
    """Multiply each binary polynomial, counting by its largest coefficient."""
    totals = [0] * (n + 1)
    for bits in range(1 << (n - 1)):
        support = [0, *(i for i in range(1, n) if bits & (1 << (i - 1))), n]
        square = [0] * (2 * n + 1)
        for a in support:
            for b in support:
                square[a + b] += 1
        totals[n + 1 - max(square)] += 1
    return totals


def verify(binary):
    direct = {n: direct_small(n) for n in range(7, 15)}
    for d in (6, 7):
        stable = (d + 1) ** 2 + 1
        last_degree = 2 * (stable + 4) + 1
        records = check_output([binary, str(d), str(d + 1), str(last_degree)], text=True)
        rows = [tuple(map(int, line.split())) for line in records.splitlines()]
        assert len(rows) == last_degree - d
        for n, (deficit, m, e, count) in enumerate(rows, start=d + 1):
            assert (deficit, m, e) == (d, n // 2, n % 2)
            coefficients, first = FORMULAS[d, e]
            expected = sum(c * comb(m, j) for j, c in enumerate(coefficients))
            if m >= first:
                assert count == expected, (d, n, count, expected)
            if m == first - 1:
                assert count != expected, (d, n)
            if n in direct:
                assert count == direct[n][d], (d, n)
            if m >= stable:
                assert count == diagonal_count(n, d), (d, n)
        print(f'Deficit {d} verified through degree {last_degree}', flush=True)


if __name__ == '__main__':
    verify(Path(sys.argv[1]).resolve())
