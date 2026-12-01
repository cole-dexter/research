"""Evaluate the two-replica weights and the five-replica invariant via marginal purities."""

from fractions import Fraction
from itertools import combinations, product


def reduced_state(amplitudes, sites):
    """Partial trace of a real, integer-amplitude pure state before normalization."""
    sites = set(sites)
    result = {}
    for left, a in amplitudes.items():
        for right, b in amplitudes.items():
            if any(x != y for i, (x, y) in enumerate(zip(left, right)) if i not in sites):
                continue
            key = (tuple(left[i] for i in sorted(sites)), tuple(right[i] for i in sorted(sites)))
            result[key] = result.get(key, 0) + a * b
    return result


def determinant3(matrix):
    def entry(i, j):
        return matrix.get(((i,), (j,)), 0)
    return sum(
        entry(0, i) * (entry(1, (i + 1) % 3) * entry(2, (i + 2) % 3)
                       - entry(1, (i + 2) % 3) * entry(2, (i + 1) % 3))
        for i in range(3)
    )


def evaluate(amplitudes):
    norm = sum(a * a for a in amplitudes.values())
    purities = {}
    for size in range(6):
        for sites in combinations(range(5), size):
            matrix = reduced_state(amplitudes, sites)
            purities[sites] = Fraction(sum(a * a for a in matrix.values()), norm**2)
    weights = []
    determinants = []
    for j in range(1, 5):
        weight = sum(
            (-1)**((0 in sites) + (j in sites)) * value for sites, value in purities.items()
        ) / 32
        weights.append(weight)
        determinants.append(Fraction(determinant3(reduced_state(amplitudes, [j])), norm**3))
    return weights, determinants, sum(w * d for w, d in zip(weights, determinants))


def main():
    for active in range(4):
        anchor = {}
        for k, s in product(range(2), range(3)):
            word = [s] * 4
            word[active] = k
            anchor[(k, *word)] = 1
        weights, determinants, invariant = evaluate(anchor)
        assert weights == [Fraction(1, 8) if i == active else 0 for i in range(4)]
        assert determinants == [0 if i == active else Fraction(1, 27) for i in range(4)]
        assert invariant == 0
    primitive = {(k, s, s, s, s): row[s] for k, row in enumerate(((1, 2, 2), (2, 1, -2)))
                 for s in range(3)}
    weights, determinants, invariant = evaluate(primitive)
    assert weights == [Fraction(1, 32)] * 4
    assert min(determinants) > 0 and invariant == Fraction(25, 5832)
    print('Four projector–GHZ frames: the active weight is 1/8 and the invariant is zero.')
    print('Full local ranks, integer frame: weights', weights, 'invariant', invariant)


if __name__ == '__main__':
    main()
