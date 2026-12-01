"""Exact certificate for every complex parameter of the specified Alice pencil."""

from fractions import Fraction

import numpy as np

from path import chosen_basis, compression, integer_certificate, plane


def direct_cross(left, right):
    """Compute the 162-by-162 compression by acting on physical basis columns."""
    outputs = np.zeros((162, 162), dtype=np.int64)
    assert np.max(abs(left)) <= 3 and np.max(abs(right)) <= 3
    for j, b in np.ndindex(2, 81):
        state = np.zeros((81, 81), dtype=np.int64)
        state[:, b] = right[:, j]
        tensor = state.reshape((3,) * 8)
        for k in range(4):
            local = np.moveaxis(tensor, (k, k + 4), (0, 1))
            diagonal_sum = local[0, 0] + local[1, 1] + local[2, 2]
            local *= 2
            for a in range(3):
                local[a, a] -= diagonal_sum
        outputs[:, 81 * j + b] = (left.T @ state).ravel()
    return outputs


def controls(anchor, cross, direction, phase_real, phase_imag):
    """Twice the Bernstein controls, rescaled in the 27 kernel coordinates."""
    cross_real = phase_real * (cross + cross.T)
    cross_imag = phase_imag * (cross - cross.T)
    assert not np.any(anchor[:27]) and not np.any(cross[:27, :27])
    for k in range(3):
        real, imag = np.zeros_like(anchor), np.zeros_like(anchor)
        real[:27, :27] = 2 * direction[:27, :27]
        real[:27, 27:] = (2 - k) * cross_real[:27, 27:] + k * direction[:27, 27:]
        imag[:27, 27:] = (2 - k) * cross_imag[:27, 27:]
        real[27:, :27] = real[:27, 27:].T
        imag[27:, :27] = -imag[:27, 27:].T
        real[27:, 27:] = [2 * anchor, cross_real, 2 * direction][k][27:, 27:]
        if k == 1:
            imag[27:, 27:] = cross_imag[27:, 27:]
        yield np.block([[real, -imag], [imag, real]])


def main():
    A, B = plane(20261201)
    basis = chosen_basis()
    matrices = []
    for left, right in ((A, A), (A, B), (B, B)):
        block = compression(left, right)
        assert np.array_equal(block, direct_cross(left, right))
        matrices.append(basis.T @ block @ basis)
    lower_bounds = []
    for x, y in ((1, 1), (-1, 1), (-1, -1), (1, -1)):
        start, mid, end = controls(*matrices, x, y)
        assert max(int(np.max(abs(c))) for c in (start, mid, end)) < 2**40
        # Subdivide the quadratic at one half. The shared middle control occurs twice.
        for matrix in (
            4 * start,
            2 * (start + mid),
            start + 2 * mid + end,
            2 * (mid + end),
            4 * end,
        ):
            result = integer_certificate(matrix)
            if not result:
                raise ArithmeticError(
                    f"Could not certify control at phase vertex {(x, y)}."
                )
            gap, scale = result
            lower_bounds.append(Fraction(gap, 8 * scale**2))
    assert min(lower_bounds) >= 18
    print("20 integer control certificates at four phase vertices.")
    print("Minimum lower bound for the rescaled pencil:", min(lower_bounds))


if __name__ == "__main__":
    main()
