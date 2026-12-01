"""Finite replays for the MinMaxSTC approximation proof, using exact arithmetic."""
from fractions import Fraction
from itertools import combinations, permutations, product


def triangular(n):
    return n * (n + 1) // 2


def compositions(total, length):
    if length == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in compositions(total - first, length - 1):
                yield (first, *rest)


def check_gap():
    configs = 0
    for m in range(2, 9):
        for q in range(2, 14):
            costs = []
            for extras in compositions(m, m):
                loads = [q - 1 + extra for extra in extras]
                assert sum(loads) == m * q
                costs.append(sum(map(triangular, loads)))
                configs += 1
            yes = m * triangular(q) + triangular(m - 1)
            no = triangular(m * q)
            assert max(costs) == yes
            expected_difference = Fraction((m - 1) * (q + m), q * (q + 1) + m - 1)
            assert m - Fraction(no, yes) == expected_difference
        for eta in (Fraction(1, 3), Fraction(1, 7), Fraction(1, 11)):
            q = max(m, int(2 * (m - 1) / eta) + 1)
            yes = m * triangular(q) + triangular(m - 1)
            assert (m - eta) * yes < triangular(m * q)
    print(f"Checked {configs} near-balanced load vectors and 21 strict threshold choices.")


def serial_cost(jobs, p, w):
    now = 0
    cost = 0
    for j in jobs:
        now += p[j]
        cost += w[j] * now
    return cost


def check_smith():
    # Include ties, zero processing time, zero weight, and a rational duration.
    p = [5, 2, 0, 3, Fraction(3, 2)]
    w = [10, 1, 5, 0, 3]
    jobs = range(len(p))
    smith = sorted(jobs, key=lambda j: (w[j] == 0, Fraction(p[j], w[j]) if w[j] else 0))
    nchecked = 0
    for length in range(1, len(p) + 1):
        for scenario in combinations(jobs, length):
            ordered = [j for j in smith if j in scenario]
            best_one = serial_cost(ordered, p, w)
            assert best_one == min(serial_cost(seq, p, w) for seq in permutations(scenario))
            # Arbitrary feasible local machine orders are represented by a global
            # permutation restricted to each machine. Some representations repeat.
            for m in (2, 3):
                for assignment in product(range(m), repeat=length):
                    machine = dict(zip(scenario, assignment))
                    for seq in permutations(scenario):
                        now = [0] * m
                        completion = {}
                        for j in seq:
                            i = machine[j]
                            now[i] += p[j]
                            completion[j] = now[i]
                        parallel = sum(w[j] * completion[j] for j in scenario)
                        serialized = sorted(scenario, key=completion.__getitem__)
                        time = 0
                        for j in serialized:
                            time += p[j]
                            assert time <= m * completion[j]
                        assert best_one <= serial_cost(serialized, p, w) <= m * parallel
                        nchecked += 1
    print(f"Checked Smith order and serial comparison in {nchecked} finite configurations.")


if __name__ == "__main__":
    check_gap()
    check_smith()
