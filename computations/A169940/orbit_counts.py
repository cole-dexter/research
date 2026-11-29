"""Reproduce the deficit-five diagonal of A169940 by reflection orbits.

Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.
Running this module verifies the finite range and prints one (n, count) per row.
"""
from itertools import combinations, product


def cumulative(n, d):
    """Return all omission masks whose polynomial has thickness at least n+1-d."""
    qualifying = set()
    for h in range(-d, d + 1):
        s = n + h
        if not 0 <= s <= 2 * n:
            continue

        left, right = max(0, s - n), min(n, s)
        free = [site for site in range(1, n) if site < left or site > right]
        outside_masks = [
            sum(1 << site for site in subset)
            for size in range(len(free) + 1)
            for subset in combinations(free, size)
        ]

        pairs = []
        for i in range(left, (s + 1) // 2):
            j = s - i
            choices = [1 << site for site in (i, j) if 0 < site < n]
            if len(choices) == 2:
                choices.append(choices[0] | choices[1])
            if choices:
                pairs.append(choices)

        midpoint = [(0, 0)]
        if s % 2 == 0 and 0 < s // 2 < n:
            midpoint.append((1, 1 << (s // 2)))
        for cost, middle_mask in midpoint:
            remaining = d - abs(h) - cost
            for size in range(remaining // 2 + 1):
                for chosen in combinations(pairs, size):
                    for holes in product(*chosen):
                        active_mask = middle_mask | sum(holes)
                        qualifying.update(active_mask | extra for extra in outside_masks)
    return qualifying


def diagonal_count(n, d):
    return len(cumulative(n, d)) - len(cumulative(n, d - 1))


def proposed_formula(n):
    m = n // 2
    if n % 2:
        return 5 * m * m - 9 * m - 14
    return (19 * m * m - 41 * m - 58) // 2


if __name__ == '__main__':
    for n in range(5, 80):
        count = diagonal_count(n, 5)
        if n >= (11 if n % 2 else 18):
            assert count == proposed_formula(n), (n, count)
        print(n, count)
