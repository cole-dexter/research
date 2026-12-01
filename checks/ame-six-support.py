"""Check the two finite steps in notes/ame-six-support.md using only Python 3."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product


def possible_active_sizes(m):
    """Apply the degree, pair-capacity and saturated-tuple incidence bounds."""
    surviving = []
    for sizes in combinations_with_replacement(range(2, min(6, m // 2) + 1), 4):
        pair_capacities = [a * b for a, b in combinations(sizes, 2)]
        if min(pair_capacities) < m:
            continue
        if sum(pair_capacities) - 6 * m < 6 * sum(sizes) - 4 * m - (36 - m):
            continue
        surviving.append(sizes)
    return surviving


def ternary_histogram():
    """Histogram of the smallest extension count on an allowed pair cell."""
    letters = range(3)
    pairs = list(combinations(range(4), 2))
    permutations3 = list(permutations(letters))
    hist = Counter()
    for remaining in product(permutations3, repeat=3):
        # Relabel the last three parties to make all matchings from party 0 identities.
        forbidden = {(0, j): tuple(letters) for j in (1, 2, 3)}
        forbidden.update(zip(((1, 2), (1, 3), (2, 3)), remaining))
        extensions = {(i, j, a, b): 0 for i, j in pairs for a in letters for b in letters
                      if forbidden[i, j][a] != b}
        for x in product(letters, repeat=4):
            if all(forbidden[i, j][x[i]] != x[j] for i, j in pairs):
                for i, j in pairs:
                    extensions[i, j, x[i], x[j]] += 1
        hist[min(extensions.values())] += 1
    return hist


def main():
    expected = {
        4: [(2, 2, 2, 2)],
        6: [(3, 3, 3, 3)],
        8: [(2, 4, 4, 4), (3, 3, 4, 4), (3, 4, 4, 4), (4, 4, 4, 4)],
    }
    for m in range(1, 9):
        sizes = possible_active_sizes(m)
        if sizes != expected.get(m, []):
            raise RuntimeError(f"Unexpected active sizes for m={m}: {sizes}")
        print(f"m={m}: {sizes}")
    hist = ternary_histogram()
    if hist != {0: 201, 1: 15}:
        raise RuntimeError(f"Unexpected ternary case counts: {hist}")
    print("Ternary cases by smallest extension count:", dict(sorted(hist.items())))


if __name__ == "__main__":
    main()
