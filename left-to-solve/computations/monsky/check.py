"""Check the maximal order at p=13 and the first nine Fourier coefficients.

Only Python's standard library is needed. The basis in the proof is 1,e,f,g.
All fractions, including the coefficients in this basis, are exact.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product

BASIS = [
    (F(1), F(0), F(0), F(0)),
    (F(1, 2), F(0), F(1, 2), F(0)),
    (F(0), F(1, 2), F(0), F(1, 2)),
    (F(0), F(0), F(1, 7), F(1, 7)),
]


def multiply(x, y):
    """Quaternion multiplication in the ambient basis 1,i,j,ij."""
    a, b, c, d = x
    e, f, g, h = y
    return (
        a*e - 13*b*f - 7*c*g - 91*d*h,
        a*f + b*e + 7*c*h - 7*d*g,
        a*g + c*e - 13*b*h + 13*d*f,
        a*h + d*e + b*g - c*f,
    )


def coordinates(x):
    """Convert from 1,i,j,ij to 1,e,f,g."""
    a, b, c, d = x
    return a-c+d-b, 2*(c-d+b), 2*b, 7*(d-b)


def det(m):
    if not m:
        return 1
    return sum((-1)**j * x * det([r[:j] + r[j+1:] for r in m[1:]])
               for j, x in enumerate(m[0]))


def check_order():
    table = [[coordinates(multiply(x, y)) for y in BASIS] for x in BASIS]
    assert all(z.denominator == 1 for row in table for cell in row for z in cell)
    assert table[1][1] == (-2, 1, 0, 0)
    assert table[2][2] == (-26, 0, 0, 0)
    assert table[3][3] == (-2, 0, 0, 0)
    assert table[1][2] == (-2, 4, 4, -14)
    assert table[1][3] == (-1, 1, 1, -3)
    assert table[2][3] == (-5, -3, -1, 4)
    gram = [[2*sum(w*a*b for w, a, b in zip((1, 13, 7, 91), x, y))
             for y in BASIS] for x in BASIS]
    assert gram == [[2, 1, 0, 0], [1, 4, 0, 1], [0, 0, 52, 13], [0, 1, 13, 4]]
    assert det(gram) == 13**2
    print("Order multiplication and Gram matrix verified. Determinant =", det(gram))


def negative_trace(x, y):
    """Return minus the field trace of (x+yJ)^96, where J^2=6 mod 13."""
    a, b = 1, 0
    for _ in range(96):
        a, b = (a*x + 6*b*y) % 13, (a*y + b*x) % 13
    assert (a*a - 6*b*b) % 13 == 1
    return (-2*a) % 13


def check_table():
    expected = [
        (0, 0, 0, 1, 1, 1, 1),
        (0, 2, 0, 1, 3, -4, 3),
        (0, 2, 2, 0, 4, -3, -3),
        (2, 4, 0, 1, 0, -7, 7),
        (0, 2, 2, 2, 6, -1, -1),
        (4, 2, 4, 2, -2, 5, -2),
        (2, 0, 4, 2, 1, 8, -6),
        (6, 4, 2, 3, -6, 1, 8),
        (6, 2, 4, 1, -8, 6, -1),
    ]
    counts = Counter()
    for a, b, c, d in product(range(-10, 11), repeat=4):
        n = a*a + a*b + 2*b*b + 26*c*c + 2*d*d + b*d + 13*c*d
        if not 1 <= n <= 9:
            continue
        x, y = (a + 7*b) % 13, (7*b + 2*d) % 13
        assert (x*x - 6*y*y - n) % 13 == 0
        s = negative_trace(x, y)
        assert s in (3, 5, 6, 11)
        counts[n, s] += 1
    print("n M3 M5 M6 M(-2) A B C")
    for n, row in enumerate(expected, 1):
        raw = [counts[n, s] for s in (3, 5, 6, 11)]
        assert all(x % 2 == 0 for x in raw) and all(x % 4 == 0 for x in raw[:3])
        m = [x//2 for x in raw]
        coeffs = [sum(m) - 7*(x//2) for x in m[:3]]
        assert tuple(m + coeffs) == row, (n,m,coeffs,row)
        print(n, *m, *coeffs)


if __name__ == "__main__":
    check_order()
    check_table()
