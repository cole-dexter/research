"""Exact two-sided Schur certificates on every four-qutrit stabilizer orbit."""
import argparse
from collections import Counter
from math import gcd, lcm

import numpy as np
from flint import fmpz_mat
from anchors import F, classes, diff, enc, graph, harmonics, neg, summ


def integer_blocks(adjacency, sign):
    a, b = harmonics(adjacency)
    diagonal = a[:, 0]
    assert np.all(diagonal > 0) and not b[:, 0].any()
    denominator = lcm(*map(int, diagonal))
    largest = max(int(np.max(np.abs(a))), int(np.max(np.abs(b))))
    bound = largest*denominator + 3*largest**2*(denominator//int(np.min(diagonal)))
    assert 4*bound < 2**62  # All integer array operations below fit in signed 64 bits.
    rows, cols = np.arange(81)[:, None], np.arange(81)[None, :]
    for label, h in enumerate(F):
        if label > neg[label]:
            continue
        delta = enc(summ-h)
        u, v = a[delta, neg[cols]], b[delta, neg[cols]]
        p, q = a[delta, rows], b[delta, rows]
        scale = denominator // diagonal[delta]
        re = a[delta, diff]*denominator + sign*(u*p-v*q)*scale
        im = b[delta, diff]*denominator + sign*(u*q+v*p-v*q)*scale
        if sign == -1:
            assert not re[0].any() and not im[0].any()
            assert not re[:, 0].any() and not im[:, 0].any()
            re, im = re[1:, 1:], im[1:, 1:]
        matrix = np.block([[2*re-im, -re-im], [-re+2*im, 2*re-im]])
        assert np.array_equal(matrix, matrix.T)
        common = int(np.gcd.reduce(matrix.ravel()))
        physical_denom = 2592*denominator
        divisor = gcd(common, physical_denom)
        yield label, matrix//common, common//divisor, physical_denom//divisor


def kernel_dimension(matrix):
    """Check PSD via exact characteristic polynomials of independent components."""
    remaining = set(range(len(matrix)))
    nullity = 0
    while remaining:
        component = frontier = {min(remaining)}
        while frontier:
            neighbors = set(np.nonzero(np.any(matrix[list(frontier)] != 0, axis=0))[0])
            frontier = neighbors - component
            component = component | frontier
        remaining -= component
        indices = sorted(component)
        block = matrix[np.ix_(indices, indices)]
        # FLINT returns coefficients of det(xI+block), in ascending order.
        coeffs = list(fmpz_mat((-block).tolist()).charpoly())
        assert coeffs[-1] == 1
        assert all(c >= 0 for c in coeffs), "negative eigenvalue"
        nullity += next(i for i, c in enumerate(coeffs) if c)
    return nullity


def verify(index, adjacency, sign):
    # Check A+R^Gamma >= I/200 in all classes; for A-R^Gamma check either
    # nonnegativity or a gap I/50 on the forced-kernel complement.
    gap_denominator = 200 if sign == 1 else (50 if index >= 3 else None)
    results = Counter()
    for label, matrix, numer, denom in integer_blocks(adjacency, sign):
        if gap_denominator is not None:
            eye = np.eye(len(matrix)//2, dtype=np.int64)
            norm = np.block([[2*eye, -eye], [-eye, 2*eye]])
            factor = 2*gap_denominator*numer
            assert int(np.max(np.abs(matrix)))*factor + 2*denom < 2**62
            matrix = factor*matrix - denom*norm
            matrix //= np.gcd.reduce(matrix.ravel())
        nullity = kernel_dimension(matrix)
        results[nullity] += 1 + int(label != 0)
    expected = [30, 6, 2, 0, 0, 0, 0][index] if sign == -1 else 0
    assert results == {expected: 81}, results
    return expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sign", choices=("both", "minus", "plus"), default="both")
    arguments = parser.parse_args()
    for index, (seed, count) in enumerate(classes()):
        for sign in (-1, 1):
            if (sign == 1 and arguments.sign == "minus") or (sign == -1 and arguments.sign == "plus"):
                continue
            nullity = verify(index, graph(seed), sign)
            print(f"class {index}, {count} graphs, sign {sign:+}, 81 sectors passed, "
                  f"tested real nullity {nullity} per sector", flush=True)
