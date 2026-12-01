"""Two occupied syndrome blocks on a complete collective Weyl line (numerical)."""

import argparse
from itertools import combinations, product

import numpy as np

from logical_product_search import MINUS, PLUS, random_unit, residual_kernel, word_index


def conditional_matrix(vectors, average, cross, shifts):
    left, right = vectors[:, shifts]

    def contract(first, second, weights):
        return np.einsum('ui,uj,uij->ij', first, second.conj(), weights)

    first = contract(left, left, average)
    second = contract(right, right, average)
    off_diagonal = contract(left, right, cross)
    return np.block([[first, off_diagonal], [off_diagonal.conj().T, second]])


def direct_energy(left, right, offset):
    """Decode the two dyads and apply the physical partial-trace definition."""
    collective = np.zeros((3, 27, 3, 27), dtype=complex)
    for t in range(2):
        collective[(offset + t) % 3, :, t, :] = np.outer(left[t], right[t].conj())
    indices = []
    for word in product(range(3), repeat=4):
        t = sum(word) % 3
        indices.append(t * 27 + word_index(np.array(word[:3]) - t))
    physical = collective.reshape(81, 81)[np.ix_(indices, indices)]
    total = 0.
    for size in range(5):
        for sites in combinations(range(4), size):
            block = physical.reshape((3,) * 8)
            n = 4
            for j in reversed(sites):
                block = block.trace(axis1=j, axis2=j + n)
                n -= 1
            total += (-0.5) ** size * np.vdot(block, block).real
    return total / np.vdot(physical, physical).real


def normalize_rows(vectors):
    result = vectors.copy()
    for i, vec in enumerate(vectors):
        norm = np.linalg.norm(vec)
        if norm:
            result[i] /= norm
        else:
            result[i, 0] = 1.
    return result


def search(offset, kernel, rng, starts, max_steps):
    phase = np.exp(-2j * np.pi * np.arange(3) / 3)
    average = kernel[offset].mean(axis=0)
    cross = np.einsum('k,kuij->uij', phase, kernel[offset]) / 3
    best = np.inf
    for _ in range(starts):
        right = np.array([random_unit(rng), random_unit(rng)])
        previous = np.inf
        for _ in range(max_steps):
            alice = conditional_matrix(right, average, cross, MINUS)
            left = np.linalg.eigh(alice)[1][:, 0].reshape(2, 27)
            left = normalize_rows(left)
            bob = conditional_matrix(left, average.conj(), cross.conj(), PLUS)
            values, vectors = np.linalg.eigh(bob)
            right = vectors[:, 0].reshape(2, 27)
            energy = values[0]
            if energy < best:
                replay = direct_energy(left, right, offset)
                if abs(energy - replay) > 1e-10:
                    raise ValueError('Physical and charge-block energies disagree')
                best = energy
                best_replay = replay
            if abs(previous - energy) < 1e-11:
                break
            previous = energy
            right = normalize_rows(right)
    print(f"Offset {offset}, {starts} starts: minimum {best:.12g}, physical replay {best_replay:.12g}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, default=1291)
    parser.add_argument('--starts', type=int, default=85)
    parser.add_argument('--steps', type=int, default=90)
    args = parser.parse_args()
    if min(args.starts, args.steps) < 1:
        parser.error('starts and steps must be positive')
    rng = np.random.default_rng(args.seed)
    kernel = residual_kernel().reshape(3, 3, 27, 27, 27)
    for offset in (0, 1):
        search(offset, kernel, rng, args.starts, args.steps)
