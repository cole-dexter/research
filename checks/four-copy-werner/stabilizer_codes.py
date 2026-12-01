"""Check the finite part of the four-qutrit stabilizer-support endpoint bound.

Use Python 3.9+ with no dependencies. Pauli labels (x,z) denote X^x Z^z
modulo scalar phase and have symplectic product x*z' - z*x' over F_3.
"""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product

FIELD = range(3)
ZERO = (0, 0)
PAULIS = tuple(product(FIELD, repeat=2))

# Each element lists the first and second generators' Pauli labels at one site.
# These are the orbits of ordered pairs under SL(2,3) at that site.
SITE_TYPES = (
    (ZERO, ZERO),
    ((1, 0), ZERO), (ZERO, (1, 0)),
    ((1, 0), (1, 0)), ((1, 0), (2, 0)),
    ((1, 0), (0, 1)), ((1, 0), (0, 2)),
)


def symplectic(left, right):
    return (left[0] * right[1] - left[1] * right[0]) % 3


def site_combination(a, left, b, right):
    return ((a * left[0] + b * right[0]) % 3,
            (a * left[1] + b * right[1]) % 3)


def commuting_generators(types):
    first, second = zip(*(SITE_TYPES[index] for index in types))
    if sum(symplectic(left, right) for left, right in zip(first, second)) % 3:
        return None
    subgroup = [tuple(site_combination(a, left, b, right)
                      for left, right in zip(first, second))
                for a, b in product(FIELD, repeat=2)]
    if len(set(subgroup)) != 9:
        return None
    return first, second, subgroup


def bell_blocks(first, second, subgroup):
    """Return each Bob syndrome's spectrum, multiplied by 9*2**copies."""
    copies = len(first)
    unseen = set(product(PAULIS, repeat=copies))
    blocks = defaultdict(list)
    while unseen:
        representative = unseen.pop()
        syndrome = tuple(sum(symplectic(a, b) for a, b in zip(representative, generator)) % 3
                         for generator in (first, second))
        eigenvalue = 0
        for shift in subgroup:
            word = tuple(site_combination(1, a, 1, b) for a, b in zip(representative, shift))
            unseen.discard(word)
            zeros = word.count(ZERO)
            eigenvalue += (-1) ** zeros * 2 ** (copies - zeros)
        blocks[syndrome].append(eigenvalue)
    # The syndrome labels are all pairs of ternary generator eigenvalue exponents.
    # Each logical Bell eigenspace has one representative modulo the stabilizer.
    logical_dimension = 3 ** (copies - 2)
    if set(blocks) != set(PAULIS) or any(len(values) != logical_dimension ** 2
                                         for values in blocks.values()):
        raise ValueError("Incorrect syndrome or logical Bell count")
    return blocks


def check():
    counts = Counter()
    sectors = Counter()
    idle_spectra = Counter()

    for types in combinations_with_replacement(range(len(SITE_TYPES)), 4):
        generators = commuting_generators(types)
        if generators is None:
            continue
        first, second, subgroup = generators
        minimum_weight = min(4 - word.count(ZERO) for word in subgroup if word != (ZERO,) * 4)

        if minimum_weight in (1, 2):
            # Remove a fixed local state or a repetition pair in the written proof.
            counts[f"minimum weight {minimum_weight}"] += 1
        elif 0 in types:
            # The inactive site is first in the sorted list. The other three
            # form the [[3,1,2]] code up to local Clifford transformations.
            if types not in ((0, 5, 5, 5), (0, 6, 6, 6)):
                raise ValueError(f"Unexpected idle-site code {types}")
            counts["idle site, separable remaining block"] += 1
            blocks = bell_blocks(first[1:], second[1:], [word[1:] for word in subgroup])
            for values in blocks.values():
                low = min(values)
                if low < 0 or sum(value - low for value in values) > 3 * low:
                    raise ValueError(f"Separable minorant failed for {types}, {values}")
                idle_spectra[tuple(sorted(Counter(values).items()))] += 1
        else:
            counts["four active sites, minimum weight at least 3"] += 1
            for values in bell_blocks(first, second, subgroup).values():
                values.sort()
                if values[0] >= 0:
                    sectors["positive semidefinite"] += 1
                else:
                    # A normalized vector of Schmidt rank at most 2 has squared
                    # overlap at most 2/9 with any nine-dimensional Bell vector.
                    if 2 * sum(values[:4]) + values[4] < 0:
                        raise ValueError(f"Overlap bound failed for {types}, {values[:5]}")
                    sectors["Schmidt overlap bound"] += 1

    if counts != {"minimum weight 1": 30, "minimum weight 2": 31,
                  "idle site, separable remaining block": 2,
                  "four active sites, minimum weight at least 3": 16}:
        raise ValueError(f"Unexpected code counts: {counts}")
    if sectors != {"positive semidefinite": 87, "Schmidt overlap bound": 57}:
        raise ValueError(f"Unexpected sector counts: {sectors}")
    if idle_spectra != {((36, 6), (54, 3)): 16, ((36, 8), (63, 1)): 2}:
        raise ValueError(f"Unexpected idle-site spectra: {idle_spectra}")
    for category, count in counts.items():
        print(f"{category}: {count} generator profiles")
    for category, count in sectors.items():
        print(f"{category}: {count} four-active-site sectors")
    print("Both idle-site profiles pass all nine separability checks.")


if __name__ == "__main__":
    check()
