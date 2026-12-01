"""Independently check the two-site grouping on Gaussian-integer physical vectors."""

from itertools import product

import numpy as np


def matrix_unit_sum(a0, b0, a1, b1, sign):
    # Each vector is represented by its real and imaginary integer arrays.
    def outer(a, b):
        return (
            np.outer(a[0], b[0]) + np.outer(a[1], b[1]),
            np.outer(a[1], b[0]) - np.outer(a[0], b[1]),
        )

    first, second = outer(a0, b0), outer(a1, b1)
    return tuple(x + sign * y for x, y in zip(first, second))


def scaled_form(matrix, dims):
    """Return 2^n q_n using integer partial traces."""
    result = 0
    for mask in product((False, True), repeat=len(dims)):
        partial = matrix.reshape((*dims, *dims))
        axes = len(dims)
        for site in reversed(range(len(dims))):
            if mask[site]:
                partial = partial.trace(axis1=site, axis2=site + axes)
                axes -= 1
        result += (-1) ** sum(mask) * 2 ** axes * int((partial * partial).sum())
    return result


def trial(seed, crossed):
    rng = np.random.default_rng(seed)
    branches = rng.integers(-2, 3, size=(4, 2, 3, 3, 3, 3))
    # On site 0 Alice branch 0 occupies |0>, Alice branch 1 its complement.
    branches[0, :, 1:] = 0
    branches[2, :, :1] = 0
    # On site 1 the same distinction may instead be made by Bob.
    offset = int(crossed)
    branches[offset, :, :, 1:] = 0
    branches[2 + offset, :, :, :1] = 0
    a0, b0, a1, b1 = branches.reshape(4, 2, 81)
    plus = matrix_unit_sum(a0, b0, a1, b1, 1)
    minus = matrix_unit_sum(a0, b0, a1, b1, -1)
    left = sum(scaled_form(part, (3, 3, 3, 3)) for part in plus)
    right = sum(scaled_form(part, (9, 3, 3)) for part in minus)
    assert left >= right >= 0
    # Check interference equality, independently of diagonal order.
    physical_minus = sum(scaled_form(part, (3, 3, 3, 3)) for part in minus)
    grouped_plus = sum(scaled_form(part, (9, 3, 3)) for part in plus)
    assert left - physical_minus == right - grouped_plus


if __name__ == "__main__":
    for case in range(8):
        for crossed in (False, True):
            trial(105821 + case, crossed)
    print("16 exact integer four-copy/grouped comparisons, including eight mixed-party cases.")
