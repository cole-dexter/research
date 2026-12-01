"""Exact finite inequalities for an interior four-point summand. Python 3, no dependencies."""
from itertools import count


def simplex_shadows(limit):
    """Upper shadows of the lex-first homogeneous monomials in four variables.

    With x0>x1>x2>x3, order first by increasing deg(x1,x2,x3), then
    decreasing exponent of x1, then decreasing exponent of x2. The four
    products are represented after suppressing the homogenizing variable x0.
    """
    reached = set()
    sizes = [0]
    for degree in count():
        for a in range(degree, -1, -1):
            for b in range(degree - a, -1, -1):
                c = degree - a - b
                reached.update(((a, b, c), (a + 1, b, c),
                                (a, b + 1, c), (a, b, c + 1)))
                sizes.append(len(reached))
                if len(sizes) == limit + 1:
                    return sizes


def verify(limit=4095):
    f = simplex_shadows(limit)
    checked = 0
    for total in range(3, limit + 1):
        for interior in range(total - 2):
            triangles = total + interior - 2
            sum_lower = f[total] + max(total, f[interior]) - 2
            excess = sum_lower - triangles - 3
            if excess < 0 or excess * excess < 12 * triangles:
                raise ArithmeticError((total, interior, triangles, sum_lower))
            checked += 1
    print(f"All {checked:,} inequalities hold for 3 <= n <= {limit}.")
    print(f"First eleven shadow sizes (n=0 through 10): {f[:11]}")


if __name__ == "__main__":
    verify()
