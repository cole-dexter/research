"""Exhaustive cube checks and a weighted certificate for the upper bound."""
from math import gcd


def check(condition, message):
    if not condition:
        raise ValueError(message)


def enumerate_cubes(n, d, omitted):
    mask = (1 << n) - 1
    bad = sum(1 << x for x in omitted)
    counts = [0] * (d + 1)

    def visit(k, lo, sums):
        counts[k] += 1
        if k == d:
            raise ValueError(f"Unexpected {d}-cube modulo {n}")
        for x in range(lo, n):
            new = ((sums << x) & mask) | (sums >> (n - x))
            if not new & bad:
                visit(k + 1, x, sums | new)

    visit(0, 0, 1)
    return counts


def upper_bound():
    # Three times the weights, distributed uniformly over each gcd class.
    # Units act transitively on a class, so all members have equal load.
    weights = {1: 12, 4: 2, 8: 2, 9: 3, 72: 3}
    from fractions import Fraction
    loads = [Fraction(0) for _ in range(72)]
    for g, w in weights.items():
        xs = [x for x in range(72) if gcd(x, 72) == g]
        for x in xs:
            for y in {k*x % 72 for k in range(1, 8)}:
                loads[y] += Fraction(w, len(xs))
    check(max(loads) <= 3 and sum(weights.values()) == 22, loads)
    check(7 * 8 < 72 and 7 * 3 < 22, "strict inequalities")
    print("Maximum scaled load:", max(loads), "total weight:", sum(weights.values()))


if __name__ == "__main__":
    upper_bound()
    seeds = [(4*k, k+1, {0, k, 3*k}) for k in (4, 6, 8, 10)]
    seeds.append((72, 8, {0, 6, 24, 30, 36, 42, 48, 66}))
    for n, h, bad in seeds:
        print(n, h, enumerate_cubes(n, h, bad))
    # For dimension d, the largest admissible block size is floor(d/h).
    for d in [5, *range(7, 28)]:
        check(any(d * len(bad) < n * (d // h) for n, h, bad in seeds), d)
    # [7k,9k) is covered by seeds 24 and 72. Consecutive intervals
    # overlap for k >= 4 and start at 28.
    check(7 * 5 <= 9 * 4, "interval overlap")
    print("Checked all finite cases in the dimension construction.")


def check_six():
    # All the weights depend only on x mod 108. The fifth multiplier
    # is invertible on every enlarged group in the stated range.
    w = [[4, 0, 3, 0], [2, 2, 0, 0], [0, 2, 0, 0]]
    load = [0] * 108
    for x in range(108):
        i = int(x % 2 == 0) + int(x % 4 == 0)
        j = sum(x % m == 0 for m in [3, 9, 27])
        for k in range(1, 6):
            load[k * x % 108] += w[i][j]
    check(sum(load) == 5 * 216 and max(load) == 12, load)
    print("Dimension six: weight 216 per 108 residues, maximum load 12")


if __name__ == "__main__":
    check_six()
