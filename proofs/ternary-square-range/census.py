"""Count candidate divisors by prime multiplicity, independently of the Lean tree."""
# Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

from collections import Counter
import json
from math import isqrt, prod
from pathlib import Path


def census():
    source = Path(__file__).resolve().parent
    rows = json.loads((source / "certificates.json").read_text())["repunit_factors"]
    total = in_window = compatible = 0
    positions = Counter()
    for length, factors in rows.items():
        length = int(length)
        repunit = (3**length - 1) // 2
        assert prod(factors) == repunit
        lower, upper = isqrt(repunit // 6) + 1, isqrt(repunit // 4)
        powers = sorted(Counter(factors).items(), reverse=True)
        total += prod(exponent + 1 for _, exponent in powers)
        pending = [(0, 1, repunit)]
        while pending:
            index, divisor, remaining = pending.pop()
            if divisor > upper or divisor * remaining < lower:
                continue
            if index < len(powers):
                prime, exponent = powers[index]
                rest = remaining // prime**exponent
                for _ in range(exponent + 1):
                    pending.append((index + 1, divisor, rest))
                    divisor *= prime
                continue

            in_window += 1
            other = repunit // divisor
            if (other - divisor) % 2:
                continue
            compatible += 1
            square = ((other - divisor) // 2) ** 2
            position = 1
            while square and square % 3 != 2:
                square //= 3
                position += 1
            assert square and position <= length
            positions[position] += 1

    print(f"{total:,} divisors across {len(rows)} lengths")
    print(f"{in_window:,} in the windows, {compatible:,} with matching parity")
    maximum = max(positions)
    print(f"Largest first-forbidden position: {maximum} ({positions[maximum]} candidate)")
    assert (total, in_window, compatible, maximum, positions[maximum]) == (5114732, 14275, 7281, 30, 1)


if __name__ == "__main__":
    census()
