"""Replay the finite inequalities by forming the translated sets themselves (Python 3)."""
from itertools import count
from math import isqrt


def degree_vectors(parts, total):
    """Weak compositions of total, in decreasing lexicographic order."""
    if parts == 1:
        yield (total,)
        return
    for first in range(total, -1, -1):
        for tail in degree_vectors(parts - 1, total - first):
            yield (first,) + tail


def explicit_shadows(k, limit):
    """Sizes of the unions of simplex translates of initial segments of lengths 0..limit."""
    # All exponents in the products are at most limit. We can encode each
    # monomial as a distinct integer in base limit+2, including after a shift.
    steps = [(limit + 2) ** j for j in range(k - 1)]
    moves = [0] + steps
    reached = set()
    sizes = [0]
    for degree in count():
        for vector in degree_vectors(k - 1, degree):
            position = sum(v * step for v, step in zip(vector, steps))
            reached.update(position + shift for shift in moves)
            sizes.append(len(reached))
            if len(sizes) == limit + 1:
                return sizes


def verify():
    for k in range(4, 32):
        dimension = k - 1
        maximum = 2 * k - 5
        threshold = 3
        while threshold ** (dimension - 2) < (9 * maximum) ** dimension:
            threshold += 1
        sizes = explicit_shadows(k, threshold - 1)

        for n in range(3, threshold):
            if sizes[n] - n - maximum > isqrt(4 * (2 * n - 5) * maximum):
                continue
            for interior in range(n - 2):
                triangles = n + interior - 2
                for j in range(k - 2):
                    target = maximum if k >= 8 else k + j - 2
                    interior_lower = sizes[interior]
                    if k < 8 and j > 0:
                        interior_lower = max(n, interior_lower)
                    radicand = 4 * triangles * target
                    increment = isqrt(radicand)
                    # For strictness the least acceptable integer is floor(root)+1.
                    # For weak inequality it is the ceiling.
                    if k >= 5 or increment * increment < radicand:
                        increment += 1
                    if sizes[n] + interior_lower - 2 < triangles + target + increment:
                        raise ArithmeticError((k, n, interior, j))
        print(f"k={k}: explicit sets through {threshold - 1} points passed")


if __name__ == "__main__":
    verify()
