"""Numerical search over rank-two logical matrices and residual dyads (NumPy)."""

import argparse
from itertools import product

import numpy as np

WORDS = np.array(list(product(range(3), repeat=3)))
CHARGES = np.array(list(product(range(3), repeat=2)))
LABEL = {tuple(charge): index for index, charge in enumerate(CHARGES)}
LINES = sorted({
    tuple(sorted(LABEL[tuple((base + k * direction) % 3)] for k in range(3)))
    for base in CHARGES for direction in CHARGES[1:]
})
# Orthonormal basis of the logical line's coefficient plane z_0+z_1+z_2=0.
PLANE = np.array([[1, 1], [-1, 1], [0, -2]]) / np.sqrt([2, 6])


def word_index(word):
    return (word % 3) @ np.array([9, 3, 1])


PLUS = word_index(WORDS[None] + WORDS[:, None])
MINUS = word_index(WORDS[None] - WORDS[:, None])


def residual_kernel():
    character_table = np.exp(2j * np.pi * ((WORDS @ WORDS.T) % 3) / 3)
    spectrum = []
    for shift, clock in CHARGES:
        shifts = (np.column_stack((WORDS, -WORDS.sum(axis=1))) + shift) % 3
        clocks = (np.column_stack((WORDS, np.zeros(27, dtype=int)))
                  + clock - WORDS.sum(axis=1)[:, None]) % 3
        hits = ((shifts[:, None] == 0) & (clocks[None] == 0)).sum(axis=-1)
        spectrum.append((-0.5) ** hits)
    fourier = np.array(spectrum) @ character_table.T / 27
    return fourier[:, :, word_index(WORDS[:, None] - WORDS[None])]


def conditional_forms(vector, kernel, left):
    shifted = vector[MINUS if left else PLUS]
    return np.einsum('ui,uj,cuij->cij', shifted, shifted.conj(),
                     kernel if left else kernel.conj())


def best_logical_test(energies):
    best = np.inf
    for line in LINES:
        indices = list(line)
        values, vectors = np.linalg.eigh(PLANE.T @ (energies[indices, None] * PLANE))
        if values[0] < best:
            best = values[0]
            weights = np.zeros(9)
            weights[indices] = abs(PLANE @ vectors[:, 0]) ** 2
    return best, weights


def random_unit(rng):
    vector = rng.normal(size=27) + 1j * rng.normal(size=27)
    return vector / np.linalg.norm(vector)


def run(seed, starts, iterations):
    rng = np.random.default_rng(seed)
    kernel = residual_kernel()
    best = np.inf
    for _ in range(starts):
        x, y = random_unit(rng), random_unit(rng)
        previous = np.inf
        for _ in range(iterations):
            left = conditional_forms(y, kernel, True)
            energies = np.einsum('i,cij,j->c', x.conj(), left, x).real
            value, weights = best_logical_test(energies)
            best = min(best, value)
            if abs(previous - value) < 1e-12:
                break
            previous = value
            x = np.linalg.eigh(np.einsum('c,cij->ij', weights, left))[1][:, 0]
            right = conditional_forms(x, kernel, False)
            y = np.linalg.eigh(np.einsum('c,cij->ij', weights, right))[1][:, 0]
    print(f"{starts} starts, lowest numerical expectation {best:.12g}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, default=421)
    parser.add_argument('--starts', type=int, default=55)
    parser.add_argument('--iterations', type=int, default=150)
    args = parser.parse_args()
    if args.starts < 1 or args.iterations < 1:
        parser.error('starts and iterations must be positive')
    run(args.seed, args.starts, args.iterations)
