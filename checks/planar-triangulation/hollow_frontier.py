"""Finite arithmetic in the interpolation theorem for boundary summands."""

from bisect import bisect_left
from fractions import Fraction
from math import isqrt


def root_ceiling(n):
    root = isqrt(n)
    return root + (root * root < n)


def minimal_budgets(s, largest_mass):
    cap = 2 * s - 4
    affordable = [0]
    while affordable[-1] < largest_mass:
        budget = len(affordable)
        best = affordable[-1]
        # A saturated layer pays the cap, and its remaining budget also
        # bounds its own mass. At fixed budget the largest such mass is best.
        remaining = budget - cap
        if remaining >= s - 3:
            best = max(best, remaining + affordable[remaining])
        max_unsaturated = min(s - 4, (budget - s + 1) // 2)
        for mass in range(1, max_unsaturated + 1):
            charge = s - 1 + mass
            best = max(best, mass + affordable[budget - charge])
        affordable.append(best)
    return [bisect_left(affordable, n) for n in range(largest_mass + 1)]


def direct_budgets(s, largest_mass):
    # Independent recurrence, minimizing cost at fixed total mass.
    costs = [0]
    for total in range(1, largest_mass + 1):
        costs.append(min(
            min(2 * s - 4, s - 1 + mass) + max(mass, costs[total - mass])
            for mass in range(1, total + 1)
        ))
    return costs


def run():
    assert (Fraction(99, 100) * (
        Fraction(63, 64) + Fraction(3, 2) * Fraction(999, 1000)
    )) ** 2 > 6
    cases = 0
    failed = []
    for s in range(8, 128):
        cost = minimal_budgets(s, 16 * s + 5)
        assert cost[:65] == direct_budgets(s, 64)
        for i in range(s + 3, 16 * s + 1):
            # Larger j is covered by the sectional estimate.
            maximum = min(i - 3, (4 * i - 1) // (s - 2) ** 2)
            for j in range(maximum + 1):
                assert i - j >= 4
                cases += 1
                twice_w = max(s + i - 2 - 3 * j, root_ceiling(4 * s * (i + j - 2)))
                if j:
                    twice_w = max(twice_w, cost[i] + cost[j] - s)
                twice_x = max(cost[i + 3] + cost[i] - s, 2 * (s + 2) + twice_w)
                if twice_x * twice_w < 8 * s * (i - 1):
                    failed.append((s, i, j, twice_x, twice_w))
    assert cases == 141156
    assert failed == [(8, 13, 0, 40, 19)], failed
    # At N=16 the diagonal reserves cover the missing mixed coefficient.
    s, i, j, twice_x, twice_w = failed[0]
    n = i + 3
    diagonal_x = twice_x**2 - 4 * s * (n + i - 2)
    diagonal_w = twice_w**2 - 4 * s * (i + j - 2)
    deficit = 8 * s * (i - 1) - twice_x * twice_w
    assert (diagonal_x, diagonal_w, deficit) == (736, 9, 8)
    assert diagonal_x * diagonal_w >= deficit**2
    costs = minimal_budgets(s, 17)
    assert (costs[13], costs[17]) == (23, 26)
    assert (costs[17] + costs[13] - s) * twice_w >= 8 * s * (i - 1)
    print(f"Verified {cases} triples and the exceptional copositive quadratic.")


if __name__ == "__main__":
    run()
