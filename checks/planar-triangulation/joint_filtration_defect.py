"""Test literal coefficient convolution, hole rank, and the physical rectangle."""
from fractions import Fraction


def check(hole_count):
    second = {(x, y) for x in range(5) for y in range(5)}
    first = {(x, y) for x in range(2 * hole_count + 5) for y in range(6)}
    holes = [(2 + 2 * j, 2) for j in range(hole_count)]
    first.difference_update(holes)
    coeff = {(x, y): 1 + x + 7 * y + x * x * y for x, y in second}
    for column in range(hole_count):
        v = {2 * j: Fraction(int(column == j)) for j in range(hole_count)}
        for j, (x, y) in enumerate(holes):
            unknown = 2 * j + 1
            known = sum(val * coeff.get((x - pos, y), 0) for pos, val in v.items())
            v[unknown] = -known / coeff[x - unknown, y]
        prod = {}
        for (x, y), val_h in coeff.items():
            for pos, val_v in v.items():
                prod[x + pos, y] = prod.get((x + pos, y), 0) + val_h * val_v
        assert all(pos in first for pos, val in prod.items() if val)
        assert [v[x - 2] for x, _ in holes] == [int(j == column) for j in range(hole_count)]
    full_sum = {(x + u, y + v) for x, y in first for u, v in second}
    assert full_sum == {(x, y) for x in range(2 * hole_count + 9) for y in range(10)}


if __name__ == '__main__':
    for hole_count in range(1, 25):
        check(hole_count)
    print('H=1..24: full missing-coordinate rank and all physical sum sites verified')
