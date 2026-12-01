"""Exact finite arithmetic in the boundary-summand theorem. Requires Python 3."""
from math import isqrt


def ceiling_square_root(number):
    return 1 + isqrt(number - 1) if number else 0


def growth(s, size):
    # Smallest integer g >= s with 2s(size-1) <= g(g-s).
    return (s + ceiling_square_root(s*s + 8*s*(size-1)) + 1) // 2


def verify():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    raw_exceptions = []
    checked = 0
    for s in range(4, 9):
        for n in range(4, 900):
            for interior in range(1, n-2):
                checked += 1
                boundary = n-interior
                target = s-1 + ceiling_square_root(4*(s-1)*(n+interior-2))
                total_growth = growth(s, n)
                lower = total_growth + growth(s, interior)
                if boundary >= 4:
                    lower = max(lower, n-3*interior+2*s-4)
                if lower < target:
                    raw_exceptions.append((s, n, interior, target))
                    # 4+ hull vertices, or >=2 occupied triangle edges:
                    # the weaker of the two guaranteed interior counts suffices.
                    interior_sum = min(n-1-boundary//2, n-(boundary+1)//2)
                    assert total_growth + interior_sum - interior >= target
    assert raw_exceptions == [(8,20,1,31), (8,22,1,32),
                              (8,36,3,40), (8,42,4,43)]
    print(f'Checked {checked:,} parameter triples. All four initial exceptions pass the boundary count.')
    print(raw_exceptions)


if __name__ == '__main__':
    verify()
