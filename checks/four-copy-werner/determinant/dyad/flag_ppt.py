"""Exact matched-flag PPT counterexamples for Cole Dexter and GPT 6.2 Astra."""

from collections import Counter
from fractions import Fraction
from itertools import product

HALF = Fraction(1, 2)


def coefficients(offset, shift, clocks):
    shifts = (*shift, -sum(shift))
    phases = (*clocks, 0)
    h = [
        (-HALF) ** sum(
            (u + offset) % 3 == 0 and (v + b - sum(clocks)) % 3 == 0
            for u, v in zip(shifts, phases)
        )
        for b in range(3)
    ]
    d = sum(h) / 3
    k_squared = (sum(z * z for z in h) - sum(h[i] * h[(i + 1) % 3] for i in range(3))) / 9
    if not 0 <= k_squared <= HALF ** 2:
        raise ValueError((h, k_squared))
    return d, k_squared


def check(offset, shift, expected):
    counts = Counter(coefficients(offset, shift, v) for v in product(range(3), repeat=3))
    d = sum(m * x for (x, _), m in counts.items()) / 27
    k_squared = sum(m * y for (_, y), m in counts.items()) / 27
    if (d, k_squared) != expected:
        raise ValueError((d, k_squared, expected))
    print(f"a={offset}, residual shift {shift}: D={d}, |K|²={k_squared}, "
          f"normalized lifted PPT energy={(d - 2 * k_squared) / 28}")


if __name__ == "__main__":
    check(0, (0, 0, 0), (Fraction(1, 16), Fraction(27, 256)))
    check(1, (0, 2, 2), (Fraction(1, 8), Fraction(9, 64)))
    check(2, (0, 1, 1), (Fraction(1, 8), Fraction(9, 64)))
