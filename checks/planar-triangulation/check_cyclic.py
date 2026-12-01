"""Check all cyclic occupancy lists in the stated finite ranges at minimal admissible costs."""

from itertools import product
from math import isqrt


def minimum_cost(n):
    candidate = (1 + isqrt(1 + 8*n)) // 2
    return 0 if n == 0 else candidate + (candidate*(candidate-1) < 2*n)


def check(profile):
    costs = [max(minimum_cost(n), profile[j-1]-n) for j, n in enumerate(profile)]
    m = sum(costs)
    if 6*sum(profile) > m*m-3*m+6:
        raise AssertionError((profile, costs))


if __name__ == "__main__":
    tested = 0
    for q, maximum in [(3,32), (4,12), (5,8), (6,6), (7,4)]:
        for profile in product(range(maximum+1), repeat=q):
            check(profile)
            tested += 1
    print(f"Checked {tested:,} complete indexed profiles across five cyclic lengths.")
