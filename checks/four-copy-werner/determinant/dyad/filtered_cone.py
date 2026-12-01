"""Replay the filtered determinant separator using exact physical matrix entries.

Cole Dexter and GPT 6.2 Astra. Run with Python 3, standard library only.
"""

from fractions import Fraction
from itertools import product
from math import prod


# One dyad |a,b> has label 3*a+b. The four dyads in a word are ordered by
# replica, and within each replica by site. H = h^tensor4 (I - replica swap).
WORDS = list(product(range(9), repeat=4))
ANCHOR = (0, 0, 4, 0)
PROBE = (8, 0, 4, 0)


def endpoint_entry(row, col):
    """An entry of L_2(1/2), with 2h = 2I - |Omega><Omega|."""
    def doubled_h(i, j):
        return 2 * (i == j) - (i in (0, 4, 8) and j in (0, 4, 8))

    direct = prod(doubled_h(i, j) for i, j in zip(row, col))
    swapped = prod(doubled_h(i, j) for i, j in zip(row, col[2:] + col[:2]))
    return Fraction(direct - swapped, 16)


def merge(alice, bob):
    """Take Alice's coordinate of one basis word and Bob's of the other."""
    return tuple(3 * (a // 3) + (b % 3) for a, b in zip(alice, bob))


def main():
    column = {word: endpoint_entry(word, ANCHOR) for word in WORDS}
    squared_norm = sum(value**2 for value in column.values())
    trace = sum(endpoint_entry(word, word) for word in WORDS)
    if column[ANCHOR] != 0 or squared_norm != Fraction(9, 16) or trace != 3096:
        raise ValueError("Physical endpoint or anchor disagrees with the note")
    norm = Fraction(3, 4)
    w = {word: value / norm for word, value in column.items()}

    cutoff = Fraction(487, 1000)
    margin = (1 - 2 * cutoff) * (1 - cutoff)**3
    c = 1 / margin
    kappa = c**2
    epsilon = 1 / (4128 * kappa)
    identity_weight = kappa * epsilon**2

    def state_entry(i, j):
        return ((i == ANCHOR and j == ANCHOR)
                - epsilon * ((i == ANCHOR) * w[j] + w[i] * (j == ANCHOR))
                + identity_weight * (i == j))

    determinant = (1 + identity_weight) * identity_weight - epsilon**2
    state_trace = 1 + len(WORDS) * identity_weight
    mixed_term = sum(w[i] * column[i] for i in WORDS)
    expectation = column[ANCHOR] - 2 * epsilon * mixed_term + identity_weight * trace
    if determinant <= 0 or mixed_term != norm or expectation != -3 * epsilon / 4:
        raise ValueError("Separator positivity or endpoint expectation failed")

    def bob_transpose_entry(i, j):
        return state_entry(merge(i, j), merge(j, i))

    left, right = merge(ANCHOR, PROBE), merge(PROBE, ANCHOR)
    diagonal = bob_transpose_entry(left, left)
    off_diagonal = bob_transpose_entry(left, right)
    if (diagonal != identity_weight or bob_transpose_entry(right, right) != diagonal
            or off_diagonal != epsilon / 6 or diagonal - off_diagonal >= 0):
        raise ValueError("Partial-transpose witness failed")

    distance = Fraction(2, 10**9)
    if (norm - distance)**2 <= c**2 * distance * (trace + len(WORDS) * distance):
        raise ValueError("Distance certificate failed")
    print(f"Anchor column squared norm {squared_norm}, endpoint trace {trace}")
    print(f"Uniform rank-two margin on [0, 487/1000]: {margin}")
    print(f"Positive separator, normalized endpoint expectation {expectation / state_trace}")
    print("Negative Bob partial-transpose block; operator-norm distance exceeds 2e-9")


if __name__ == "__main__":
    main()
