"""Exact checks of the three-projection extremum and a hexagonal summand."""
from fractions import Fraction
from itertools import combinations, product

from check_shared_difference import hull, interiors, output


def tau(points):
    return len(points) + len(interiors(points)) - 2


def counts(points):
    return sorted(len(values) - 1 for values in (
        {x for x, _ in points}, {y for _, y in points}, {x + y for x, y in points}
    ))


def extremal(a, b, c):
    d = max(0, a + b - c)
    first_cut = d // 2
    return 2 * a * b - first_cut ** 2 - (d - first_cut) ** 2


def check_sharp_examples():
    total = 0
    for a in range(1, 8):
        for b in range(a, 9):
            for c in range(b, (a+1)*(b+1)):
                if c < a + b:
                    start = (a + b - c) // 2
                    pts = {(x, y) for x in range(a + 1) for y in range(b + 1)
                           if start <= x + y <= start + c}
                else:
                    extra = c - a - b
                    ys = [0]
                    for _ in range(b):
                        step = min(a, extra)
                        ys.append(ys[-1] + 1 + step)
                        extra -= step
                    assert extra == 0
                    pts = set(product(range(a + 1), ys))
                assert counts(pts) == [a, b, c]
                assert tau(pts) == extremal(a, b, c)
                total += 1
    return total


def zonotope(h, k, l):
    return output(set(product(range(h+1), range(k+1))), {(i, i) for i in range(l+1)})


def check_sign(A, B):
    left, right, total = tau(A), tau(B), tau(output(A, B))
    gain = total - left - right
    assert gain >= 0 and gain ** 2 >= 4 * left * right
    return gain ** 2 == 4 * left * right


def check_actual_sums():
    normal_B = zonotope(1, 1, 1)
    sample = [(x, y) for x in (0, 1, 3) for y in (0, 2, 3)]
    tested = 0
    for n in range(3, len(sample)+1):
        for subset in combinations(sample, n):
            A = set(subset)
            if len(hull(A)) < 3:
                continue
            assert tau(A) <= extremal(*counts(A))
            assert not check_sign(A, normal_B)
            tested += 1
    B = zonotope(2, 4, 2)
    translated = {(x + Fraction(1, 3), y - Fraction(4, 5)) for x, y in zonotope(1, 2, 1)}
    assert check_sign(translated, B)
    removed = translated - {(1 + Fraction(1, 3), 1 - Fraction(4, 5))}
    assert not check_sign(removed, B)
    return tested + 2


if __name__ == '__main__':
    print('Exact extremal projection triples:', check_sharp_examples())
    print('Exact hexagon comparisons:', check_actual_sums())
