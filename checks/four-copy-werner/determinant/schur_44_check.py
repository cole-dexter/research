"""Exact determinant Gram trace when every site carries the (4,4) representation."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations

REPLICAS = 4
GROUP = tuple(permutations(range(REPLICAS)))


def compose(left, right):
    return tuple(left[i] for i in right)


def fixed_subsets(permutation, size):
    return sum(
        {permutation[i] for i in subset} == set(subset)
        for subset in combinations(range(len(permutation)), size)
    )


@cache
def two_row_character(permutation):
    middle = len(permutation) // 2
    return fixed_subsets(permutation, middle) - fixed_subsets(permutation, middle - 1)


def physical_character_sum(alice, bob):
    local = alice + tuple(j + REPLICAS for j in bob)
    total = 0
    for mask in range(1 << REPLICAS):
        swaps = list(range(2 * REPLICAS))
        for j in range(REPLICAS):
            if (mask >> j) & 1:
                swaps[j], swaps[REPLICAS + j] = swaps[REPLICAS + j], swaps[j]
        size = mask.bit_count()
        total += (-1)**size * 2**(REPLICAS - size) * two_row_character(compose(local, swaps))
    return total


def main():
    trace = Counter()
    for alice in GROUP:
        for bob in GROUP:
            coefficient = 12 * two_row_character(alice) * two_row_character(bob) - sum(
                two_row_character(compose(alice, g)) * two_row_character(compose(bob, g))
                for g in GROUP
            )
            if coefficient:
                site_trace = physical_character_sum(alice, bob)
                for sites in range(1, 5):
                    trace[sites] += coefficient * site_trace**sites
    result = [Fraction(trace[sites], 24 * 144 * 16**sites) for sites in range(1, 5)]
    if result != [0, Fraction(-5, 8), Fraction(-2825, 768), Fraction(-5625, 2048)]:
        raise ArithmeticError(result)
    for sites, value in enumerate(result, 1):
        print(f"{sites} physical site(s): trace {value}")


if __name__ == "__main__":
    main()
