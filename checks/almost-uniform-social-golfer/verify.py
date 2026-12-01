"""Replay the schedules and the finite matching calculation with Python 3."""

from collections import Counter
from itertools import combinations


def field_product(q, a, b):
    """Use F_2[t]/(t^2+t+1) for order four, and prime fields otherwise."""
    if q != 4:
        return a * b % q
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & 4:
            a ^= 0b111
        b >>= 1
    return result


def schedule(q, h):
    """Use the nonvertical directions after deleting h points from x=0."""
    if q not in (4, 5, 7, 11) or not 1 <= h < q:
        raise ValueError("This replay implements q in {4, 5, 7, 11} and 1 <= h < q")
    points = [(x, y) for x in range(q) for y in range(q) if x or y >= h]
    rounds = []
    for slope in range(q):
        blocks = [[] for _ in range(q)]
        for label, (x, y) in enumerate(points, 1):
            product = field_product(q, slope, x)
            intercept = y ^ product if q == 4 else (y - product) % q
            blocks[intercept].append(label)
        rounds.append(blocks)
    return rounds


def check_schedule(rounds, q, h):
    people = list(range(1, q * q - h + 1))
    assert len(rounds) == q
    seen = set()
    for groups in rounds:
        assert Counter(map(len, groups)) == {q - 1: h, q: q - h}
        assert sorted(x for group in groups for x in group) == people
        for group in groups:
            for pair in combinations(sorted(group), 2):
                assert pair not in seen
                seen.add(pair)
    return len(seen)


def perfect_matchings(vertices):
    if not vertices:
        yield frozenset()
        return
    first, *others = vertices
    for partner in others:
        remaining = [v for v in others if v != partner]
        for matching in perfect_matchings(remaining):
            yield matching | {(first, partner)}


def check_factorizations():
    matchings = list(perfect_matchings(range(6)))
    assert len(set(matchings)) == 15
    factorizations = [
        set(candidate) for candidate in combinations(matchings, 5)
        if len(frozenset.union(*candidate)) == 15
    ]
    assert len(factorizations) == 6
    assert all(len(a & b) == 1 for a, b in combinations(factorizations, 2))
    return len(matchings), len(factorizations)


def main():
    instances = {(4, 3), (4, 2), (5, 4), (5, 3), (5, 2)}
    for q in (4, 5, 7, 11):
        for h in range(1, q):
            rounds = schedule(q, h)
            count = check_schedule(rounds, q, h)
            if (q, h) in instances:
                print(f"{q*q-h} players, {q} rounds, {count} distinct pairs")
            if (q, h) == (4, 3):
                for i, groups in enumerate(rounds, 1):
                    print(f"  Round {i}: {groups}")
    matchings, factorizations = check_factorizations()
    print(f"K6: {matchings} perfect matchings, {factorizations} factorizations;")
    print("every two factorizations have exactly one matching in common.")


if __name__ == "__main__":
    main()
