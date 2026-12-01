"""Verify the one-site dyad determinant bound and a two-site fully PPT obstruction.

Cole Dexter and GPT 6.2 Astra. NumPy proposes Cholesky factors. Integer
arithmetic certifies the lower bounds, the expectations and the three-ray identity.
"""

import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

import numpy as np


WORDS = list(product(range(3), repeat=4))
WORD_INDEX = {word: i for i, word in enumerate(WORDS)}
KLEIN = ((0, 1, 2, 3), (2, 3, 0, 1), (1, 0, 3, 2), (3, 2, 1, 0))
BOB = (1, 3)


def permutation(p):
    matrix = np.zeros((81, 81), dtype=np.int64)
    for col, word in enumerate(WORDS):
        row = WORD_INDEX[tuple(word[k] for k in p)]
        matrix[row, col] = 1
    return matrix


def partial_transpose(matrix, mask):
    axes = list(range(8))
    for i in mask:
        axes[i], axes[i + 4] = axes[i + 4], axes[i]
    return matrix.reshape((3,) * 8).transpose(axes).reshape(81, 81)


def weight_blocks(basis, mask):
    transformed = np.array([partial_transpose(b, mask) for b in basis])
    weights = [
        tuple(sum(1 - 2 * (j in mask) for j, c in enumerate(word) if c == k)
              for k in range(3))
        for word in WORDS
    ]
    groups = defaultdict(list)
    for i, weight in enumerate(weights):
        groups[weight].append(i)
    for matrix in transformed:
        for i, j in zip(*np.nonzero(matrix)):
            if weights[i] != weights[j]:
                raise ValueError("Nonzero entry between different torus weights")
    # Wire permutations commute with simultaneous relabelling of the three
    # letters. Relabelling identifies blocks whose weights differ by a permutation.
    for weight, indices in groups.items():
        if tuple(sorted(weight)) == weight:
            yield transformed[:, indices, :][:, :, indices]


def certify_positive(matrix):
    if not np.array_equal(matrix, matrix.T):
        raise ValueError("Asymmetric block")
    n = len(matrix)
    scale = 10_000
    proposed = np.linalg.cholesky(matrix - 300 * np.eye(n))
    factor = np.rint(scale * proposed).astype(np.int64)

    # Bound each integer dot product and subtraction; use Python integers if needed.
    limit = np.iinfo(np.int64).max
    matrix_max = int(np.abs(matrix).max())
    factor_max = int(np.abs(factor).max())
    if matrix_max * scale**2 + n * factor_max**2 > limit:
        matrix = matrix.astype(object)
        factor = factor.astype(object)
    residual = matrix * scale**2 - factor @ factor.T
    if residual.dtype != object and max(n, 2) * int(np.abs(residual).max()) > limit:
        residual = residual.astype(object)
    margins = 2 * np.diag(residual) - np.sum(np.abs(residual), axis=1)
    if min(margins) <= 0:
        raise ValueError("Integer residual is not strictly diagonally dominant")
    return Fraction(int(min(margins)), scale**2)


def one_site_certificate(endpoint, exchange):
    rays = json.loads(Path(__file__).with_name("one-site.json").read_text())
    group = [permutation(p) for p in KLEIN]
    target = partial_transpose(endpoint - exchange, BOB)
    for p in permutations(range(4)):
        matrix = permutation(p)
        symmetrized = sum(u @ (matrix + matrix.T) @ u.T for u in group)
        left = int(np.sum(symmetrized * target))
        right = 0
        for coefficient, mask, support in rays:
            vector = np.zeros(81, dtype=np.int64)
            for i, value in support:
                vector[i] = value
            term = vector @ partial_transpose(symmetrized, mask) @ vector
            right += int(coefficient) * int(term)
        if left != right:
            raise ValueError("One-site ray identity failed")
    print("One site: all 24 symmetrized permutation tests pass the three-ray identity")


def certify_transposes(basis, coefficients):
    for p in KLEIN:
        u = permutation(p)
        if not np.array_equal(u @ basis @ u.T, basis):
            raise ValueError("Missing party symmetry")
    if not np.array_equal(coefficients, coefficients.T):
        raise ValueError("Missing physical-site exchange symmetry")
    if not np.array_equal(basis, basis.transpose(0, 2, 1)):
        raise ValueError("Asymmetric orbit matrix")
    max_entry = int(np.abs(basis).max())
    total_weight = sum(abs(int(c)) for c in coefficients.flat)
    if total_weight * max_entry**2 >= 2**63:
        raise ValueError("Block entries could exceed signed 64-bit range")

    lower_bounds = []
    for mask in [(), (0,), (0, 1), (0, 2), (0, 3)]:
        blocks = list(weight_blocks(basis, mask))
        count = 0
        for left, right in combinations_with_replacement(blocks, 2):
            # Sum of N[a,b] times the Kronecker product of the two indicated blocks.
            matrix = np.einsum("aij,ab,bkl->ikjl", left, coefficients, right, optimize=True)
            size = left.shape[-1] * right.shape[-1]
            lower_bounds.append(certify_positive(matrix.reshape(size, size)))
            count += 1
        print(f"PT {mask}: {count} representative blocks strictly positive")
    return min(lower_bounds)


def expectations(basis, coefficients, endpoint, exchange, powers, replica_swap):
    def traces(matrix):
        return np.einsum("aij,ij->a", basis, partial_transpose(matrix, BOB))

    def form(xs, ys):
        return sum(int(coefficients[i, j]) * int(xs[i]) * int(ys[j])
                   for i, j in product(range(len(xs)), repeat=2))

    local_traces = np.trace(basis, axis1=1, axis2=2)
    trace = form(local_traces, local_traces)
    if trace <= 0:
        raise ValueError("State has nonpositive trace")
    endpoint_trace, exchange_trace = traces(endpoint), traces(exchange)
    energy = Fraction(form(endpoint_trace, endpoint_trace)
                      - form(exchange_trace, exchange_trace), 16 * trace)
    if energy != Fraction(-360659, 9203622):
        raise ValueError("Endpoint energy mismatch")

    direct = [traces(q) for q in powers]
    crossed = [traces(q @ replica_swap) for q in powers]
    polynomial = [0] * 5
    for i, j in product(range(3), repeat=2):
        numerator = form(direct[i], direct[j]) - form(crossed[i], crossed[j])
        polynomial[i + j] += Fraction(numerator, trace)
    expected = [Fraction(v, 4601811) for v in (3224793, -9958052, 7284805, -1978382, 0)]
    if polynomial != expected:
        raise ValueError("Parameter polynomial mismatch")
    # Remove the computational Alice word of the separable anchor. In site
    # order its replica labels are (0,1) at site 1 and (0,0) at site 2.
    # The filter I - Q1 tensor Q2 is real and acts on Alice alone, so it
    # commutes with the Bob partial transpose used for the stored state.
    masks = [
        np.array([int(w[0] == 0 and w[2] == k) for w in WORDS], dtype=np.int64)
        for k in (1, 0)
    ]

    def filtered_form(raw):
        local = partial_transpose(raw, BOB)

        def local_trace(operator):
            return np.einsum("aij,ji->a", basis, operator)

        values = local_trace(local)
        left = [local_trace(mask[:, None] * local) for mask in masks]
        right = [local_trace(local * mask[None, :]) for mask in masks]
        both = [local_trace(mask[:, None] * local * mask[None, :]) for mask in masks]
        return (form(values, values) - form(*left) - form(*right) + form(*both))

    survival = filtered_form(np.eye(81, dtype=np.int64))
    # 100^2 times the local two-replica operator at t=47/100.
    scaled = 100**2 * powers[0] + 47 * 100 * powers[1] + 47**2 * powers[2]
    filtered = Fraction(filtered_form(scaled) - filtered_form(scaled @ replica_swap),
                        100**4 * survival)
    if Fraction(survival, trace) != Fraction(653806721, 662660784):
        raise ValueError("Unexpected filter survival probability")
    if filtered != Fraction(-175320115841, 32690336050000):
        raise ValueError("Unexpected filtered expectation")
    print(f"Alice filter: survival {Fraction(survival, trace)}, conditional energy {filtered}")
    print(f"Trace {trace}, two-site determinant {energy}, four-site determinant {energy / 16}")


def main():
    data = json.loads(Path(__file__).with_name("two-site.json").read_text())
    coefficients = np.array(data["coefficients"], dtype=np.int64)
    basis = np.array([sum(permutation(p) for p in orbit) for orbit in data["orbits"]])
    replica_swap = permutation((2, 3, 0, 1))
    omega = np.eye(3, dtype=np.int64).ravel()
    identity = np.eye(9, dtype=np.int64)
    hit = np.outer(omega, omega)
    doubled = 2 * identity - hit
    endpoint = np.kron(doubled, doubled)
    exchange = endpoint @ replica_swap
    powers = (np.kron(identity, identity),
              -np.kron(identity, hit) - np.kron(hit, identity),
              np.kron(hit, hit))
    one_site_certificate(endpoint, exchange)
    lower = certify_transposes(basis, coefficients)
    expectations(basis, coefficients, endpoint, exchange, powers, replica_swap)
    print(f"Certified common eigenvalue lower bound for unnormalized PT blocks: {lower}")


if __name__ == "__main__":
    main()
