"""Certify four-copy Werner positivity on a specified Alice plane or test a negative direction.

Input is two columns of length 81, using [real, imag] integer entries. Independent
rational denominators in the two columns may be cleared. NumPy locates candidate
certificates. The reported signs and diagonal-dominance margins use Python integers.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
from random import Random

import numpy as np


def apply_local_maps(matrix):
    """Apply X -> 2 tr(X) I - X to each qutrit of a global matrix."""
    tensor = matrix.reshape((3,) * 8)
    for site in range(4):
        trace = tensor.trace(axis1=site, axis2=site + 4)
        tensor = -tensor
        for letter in range(3):
            key = [slice(None)] * 8
            key[site] = key[site + 4] = letter
            tensor[tuple(key)] += 2 * trace
    return tensor.reshape(81, 81)


def integer_compression(columns):
    if len(columns) != 2 or any(len(col) != 81 for col in columns):
        raise ValueError("Expected two columns of 81 Gaussian integers.")
    if any(
        len(entry) != 2 or not all(type(x) is int for x in entry)
        for col in columns
        for entry in col
    ):
        raise ValueError("Each Gaussian integer must be a pair of integers.")
    a, b = [np.array(col, dtype=object).T for col in columns]
    gram_a = sum(a[0] ** 2 + a[1] ** 2)
    gram_b = sum(b[0] ** 2 + b[1] ** 2)
    re = sum(a[0] * b[0] + a[1] * b[1])
    im = sum(a[0] * b[1] - a[1] * b[0])
    if gram_a * gram_b <= re**2 + im**2:
        raise ValueError("Columns must be linearly independent.")
    real_blocks, imag_blocks = [], []
    for x, y in (a, b):
        real_row, imag_row = [], []
        for u, v in (a, b):
            real_row.append(apply_local_maps(np.outer(x, u) + np.outer(y, v)))
            imag_row.append(apply_local_maps(np.outer(x, v) - np.outer(y, u)))
        real_blocks.append(real_row)
        imag_blocks.append(imag_row)
    real, imag = np.block(real_blocks), np.block(imag_blocks)
    if not np.array_equal(real, real.T) or not np.array_equal(imag, -imag.T):
        raise ArithmeticError("Exact compression is not Hermitian.")
    return real, imag, gram_a + gram_b


def rounded_parts(matrix, scale):
    nearest = np.frompyfunc(lambda x: int(round(x * scale)), 1, 1)
    return nearest(matrix.real), nearest(matrix.imag)


def physical_expectation(columns, bob_real, bob_imag):
    """Independent signed partial-trace expansion, scaled by 16."""
    first = np.array(columns, dtype=object)
    x, y = first[:, :, 0].T, first[:, :, 1].T
    u, v = bob_real.reshape(2, 81), bob_imag.reshape(2, 81)
    real = (x @ u - y @ v).reshape((3,) * 8)
    imag = (x @ v + y @ u).reshape((3,) * 8)
    total = 0
    for mask in range(16):
        a, b = real, imag
        count = 4
        for site in reversed(range(4)):
            if mask & (1 << site):
                a, b = (
                    a.trace(axis1=site, axis2=site + count),
                    b.trace(axis1=site, axis2=site + count),
                )
                count -= 1
        total += (-1) ** (4 - count) * 2**count * np.sum(a * a + b * b)
    return int(total)


def certificate(columns):
    real, imag, norm_bound = integer_compression(columns)
    # Check the compression against a separate physical partial-trace expansion.
    index = np.arange(162, dtype=object)
    y, z = index % 5 - 2, index * index % 7 - 3
    probe = y @ (real @ y - imag @ z) + z @ (real @ z + imag @ y)
    if probe != physical_expectation(columns, y, z):
        raise ArithmeticError("Physical partial traces disagree with the compression.")
    try:
        suggestion = real.astype(float) + 1j * imag.astype(float)
        if not np.isfinite(suggestion).all():
            return {"status": "inconclusive"}
        eigenvalues, vectors = np.linalg.eigh(suggestion)
    except (OverflowError, np.linalg.LinAlgError):
        return {"status": "inconclusive"}
    smallest = eigenvalues[0]
    if smallest <= 0:
        # Integer vector y tests exactly the global Schmidt-rank-at-most-two vector
        # sum_j A_j (tensor) y_j, with y_j the two consecutive length-81 slices.
        for bits in (20, 35, 50):
            y, z = rounded_parts(vectors[:, 0], 2**bits)
            value = y @ (real @ y - imag @ z) + z @ (real @ z + imag @ y)
            if value < 0:
                if physical_expectation(columns, y, z) != value:
                    raise ArithmeticError(
                        "The proposed negative witness failed its physical replay."
                    )
                return {
                    "status": "negative",
                    "expectation_numerator": str(value),
                    "bob": [[int(v), int(w)] for v, w in zip(y, z)],
                }
        return {"status": "inconclusive"}
    try:
        lower = np.linalg.cholesky(suggestion - np.eye(162) * (smallest / 2))
    except np.linalg.LinAlgError:
        return {"status": "inconclusive"}
    for bits in (16, 26, 40):
        scale = 2**bits
        x, y = rounded_parts(lower, scale)
        real_residual = scale**2 * real - (x @ x.T + y @ y.T)
        imag_residual = scale**2 * imag - (y @ x.T - x @ y.T)
        diag = real_residual.diagonal()
        # Hermitian Gershgorin, replacing |u+iv| by |u|+|v| off the diagonal.
        row_lower = (
            diag + abs(diag) - (abs(real_residual) + abs(imag_residual)).sum(axis=1)
        )
        gap = int(min(row_lower))
        if gap > 0:
            bound = Fraction(gap, scale**2 * 16 * norm_bound)
            return {"status": "positive", "physical_lower_bound": str(bound)}
    return {"status": "inconclusive"}


def samples():
    rand = Random(4107)

    def noise():
        return [[rand.randrange(-2, 3), rand.randrange(-2, 3)] for _ in range(81)]

    # Full-space columns and perturbations of an exactly null product-core plane.
    yield "dense", [noise(), noise()]
    tail = noise()[:27]
    perturbations = [noise(), noise()]
    for magnitude in (2, 16, 128, 1024):
        yield (
            "perturbed-" + str(magnitude),
            [
                [
                    [
                        perturbations[k][j][l]
                        + (magnitude * tail[j % 27][l] if j // 27 == k else 0)
                        for l in range(2)
                    ]
                    for j in range(81)
                ]
                for k in range(2)
            ],
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plane", type=Path, help="JSON file with exact Alice columns")
    args = parser.parse_args()
    cases = (
        [(str(args.plane), json.loads(args.plane.read_text()))]
        if args.plane
        else samples()
    )
    for name, cols in cases:
        print(json.dumps({"plane": name, **certificate(cols)}), flush=True)
