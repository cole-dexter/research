"""Reproduce the modular-symbol ranks proving uniqueness at level 169.

Rows represent Manin symbols indexed by P^1(Z/169Z). The two relations
give the relative homology quotient over Q. The eight additional symbols
are closed. Rank increases modulo 1009 certify the increases over Q.
"""

from fractions import Fraction
from math import floor

PRIME = 1009
SIZE = 182


def column(c, d):
    """Column for [c:d], using (1,j) followed by (13j,1)."""
    if c % 13:
        return (d * pow(c, -1, 169)) % 169
    assert d % 13
    return 169 + (c * pow(d, -1, 169) % 169) // 13


def insert(basis, row):
    """Incremental elimination in order of pivot creation."""
    for pivot, vec in basis.items():
        if row[pivot]:
            row = [(x - row[pivot]*y) % PRIME for x, y in zip(row, vec)]
    for pivot, entry in enumerate(row):
        if entry % PRIME:
            inverse = pow(entry, -1, PRIME)
            basis[pivot] = [x * inverse % PRIME for x in row]
            return


def relation(*pairs):
    row = [0] * SIZE
    for c, d in pairs:
        row[column(c, d)] += 1
    return row


def path(x, sign, row):
    """Add sign times the path from infinity to a rational x."""
    a, b, c, d = 0, 1, 1, 0
    while True:
        h = floor(x)
        a, b, c, d = b, a + h*b, d, c + h*d
        # The two adjacent convergents are a/c and b/d, initially 1/0 and h.
        det = b*c - a*d
        assert det in (1, -1)
        row[column(det*d, c)] += sign
        if x == h:
            return
        x = 1 / (x-h)


def hecke(n):
    """The prime-to-level Hecke operator T_n applied to {1/3, 1}."""
    assert n % 13
    row = [0] * SIZE
    for a in range(1, n+1):
        if n % a:
            continue
        d = n // a
        for b in range(d):
            path(Fraction(a+b, d), 1, row)
            path(Fraction(a+3*b, 3*d), -1, row)
    return row


def main():
    basis = {}
    reps = [(1, i) for i in range(169)] + [(13*i, 1) for i in range(13)]
    for c, d in reps:
        insert(basis, relation((c, d), (d, -c)))
        insert(basis, relation((c, d), (d, -c-d), (-c-d, c)))
    ranks = [len(basis)]
    for n in (1, 2, 3, 4, 5, 6, 8, 9):
        insert(basis, hecke(n))
        ranks.append(len(basis))
    assert ranks == list(range(153, 162))
    print("Ranks mod 1009 after the relations and the eight Hecke symbols:", *ranks)


if __name__ == "__main__":
    main()
