"""Check pa(5;4:3) by enumerating every compatible set of normalized rows."""

from collections import Counter
from itertools import combinations, product


def compatible(a, b):
    return sum(x == y for x, y in zip(a, b)) <= 1


def main():
    # Independent alphabet permutations in each column put any three
    # pairwise-disjoint designated rows in this form, in their chosen order.
    fixed = [tuple([symbol] * 5) for symbol in range(3)]
    rows = [
        row for row in product(range(4), repeat=5)
        if all(compatible(row, designated) for designated in fixed)
    ]
    # forward[i] includes only later rows. Each clique thus has exactly
    # one representation, its increasing sequence of indices.
    forward = []
    for i, a in enumerate(rows):
        compatible_later = [j for j in range(i + 1, len(rows)) if compatible(a, rows[j])]
        forward.append(sum(1 << j for j in compatible_later))

    counts = Counter()

    def enumerate_cliques(size, candidates):
        counts[size] += 1
        while candidates:
            bit = candidates & -candidates
            candidates -= bit
            i = bit.bit_length() - 1
            enumerate_cliques(size + 1, candidates & forward[i])

    enumerate_cliques(0, (1 << len(rows)) - 1)
    assert counts == {0: 1, 1: 136, 2: 3780, 3: 28140, 4: 61680, 5: 34992, 6: 3180}

    example = fixed + [tuple(map(int, s)) for s in (
        "33321", "32130", "30213", "23033", "12303", "01332",
    )]
    assert len(example) == 9
    assert all(compatible(a, b) for a, b in combinations(example, 2))
    print("Normalized extension counts, including the empty extension:")
    for size in range(max(counts) + 2):
        print(f"  {size} additional rows: {counts[size]}")
    print("Maximum with three pairwise-disjoint rows:", len(fixed) + max(counts))


if __name__ == "__main__":
    main()
