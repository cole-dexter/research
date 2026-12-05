"""Exact equal-length tests of the two-level and dyadic envelope formulas."""
from functools import lru_cache
from itertools import product


@lru_cache(maxsize=4000)
def missed(heights):
    # Strict clockwise turns lie above a chord. Keeping collinear points
    # makes the final lower chain contain every contact, including ties.
    lower = []
    for i, value in enumerate(heights):
        while len(lower) >= 2:
            u, v = lower[-2:]
            if (v-u)*(value-heights[u]) >= (i-u)*(heights[v]-heights[u]):
                break
            lower.pop()
        lower.append(i)
    return len(heights) - len(lower)


def twice_phi(a, b):
    n = len(a) - 1
    minima = []
    rank_charge = 0
    for k in range(2*n+1):
        values = {a[i] + b[k-i] for i in range(max(0, k-n), min(n, k)+1)}
        minima.append(min(values))
        left = k//2
        right = k-left
        # Even levels deliberately count the same pair twice.
        for i, j in ((left, right), (right, left)):
            rank_charge += 2*sum(z < a[i]+b[j] for z in values)
    return 2*missed(tuple(minima)) + rank_charge - 4*(missed(a)+missed(b))


if __name__ == "__main__":
    checked = 0
    for n in range(2, 6):
        for alpha, beta in ((1, 1), (1, 3), (3, 1), (2*n, 1), (1, 2*n)):
            for a in product((0, alpha), repeat=n+1):
                for b in product((0, beta), repeat=n+1):
                    assert twice_phi(a, b) >= 0, (a, b)
                    checked += 1
    for n in range(2, 41):
        profile = (0,) + tuple(2**i-1 for i in range(1, n)) + (0,)
        assert twice_phi(profile, profile) == 0, n
    print(f"{checked} two-level pairs and 39 dyadic arches passed.")
