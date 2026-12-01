"""Four-qutrit weighted graphs and the integer Fourier numerators of their Schur blocks."""
from itertools import combinations, product

import numpy as np

F = np.array(list(product(range(3), repeat=4)), dtype=np.int64)
DIGITS = np.array([27, 9, 3, 1], dtype=np.int64)
PAIRS = list(combinations(range(4), 2))


def enc(vectors):
    """Encode ternary coordinate vectors in lexicographic order."""
    return (vectors % 3) @ DIGITS


def key(adjacency):
    return tuple(int(adjacency[i, j]) for i, j in PAIRS)


def graph(edges):
    adjacency = np.zeros((4, 4), dtype=np.int64)
    for value, (i, j) in zip(edges, PAIRS):
        adjacency[i, j] = adjacency[j, i] = value
    return adjacency


def neighbors(adjacency):
    for vertex in range(4):
        for factor in (1, 2):
            other = adjacency + factor * np.outer(adjacency[:, vertex], adjacency[vertex])
            np.fill_diagonal(other, 0)
            yield other % 3

        other = adjacency.copy()
        other[vertex, :] *= -1
        other[:, vertex] *= -1
        yield other % 3

        if vertex < 3:
            order = list(range(4))
            order[vertex], order[vertex + 1] = order[vertex + 1], order[vertex]
            yield adjacency[order][:, order]


def classes():
    """Partition all ternary simple labelled graphs by LC moves and site permutations."""
    remaining = set(product(range(3), repeat=6))
    representatives = []
    while remaining:
        seed = min(remaining)
        pending = [graph(seed)]
        reached = {seed}
        while pending:
            for other in neighbors(pending.pop()):
                other_key = key(other)
                if other_key not in reached:
                    reached.add(other_key)
                    pending.append(other)
        assert reached <= remaining
        remaining -= reached
        representatives.append((seed, len(reached)))
    assert [size for _, size in representatives] == [1, 12, 80, 48, 12, 456, 120]
    return representatives


def harmonics(adjacency):
    """Return a,b with 1296*f[delta,z] = a[delta,z] + b[delta,z]*omega."""
    exponents = (F @ F.T) % 3
    chars = [(exponents == value).astype(np.int64) for value in range(3)]
    b_labels = (F @ adjacency + F[:, None, :]) % 3
    zero_sites = np.sum((F[None, :, :] == 0) & (b_labels == 0), axis=-1)
    eigenvalue_numerators = (-1)**zero_sites * 2**(4-zero_sites)
    return (eigenvalue_numerators @ (chars[0]-chars[2]),
            eigenvalue_numerators @ (chars[1]-chars[2]))


diff = enc(F[:, None, :] - F[None, :, :])
summ = F[:, None, :] + F[None, :, :]
neg = enc(-F)
