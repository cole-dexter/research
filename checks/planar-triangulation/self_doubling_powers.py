"""Check higher planar doubling gaps against direct integer sumset enumeration."""
from itertools import combinations
from math import comb, gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from iterated_summands import iterates, tau


def check_strings():
    examples = 0
    for length in range(1, 5):
        for denominator in range(2 * length + 1, 2 * length + 10):
            for dx in range(1, 4):
                for dy in range(1, 4):
                    if length * (dx + dy) >= denominator:
                        continue
                    q = denominator // gcd(denominator, dx, dy)
                    seed = {(i * dx, i * dy) for i in range(length + 1)}
                    seed.update({(denominator, 0), (0, denominator)})
                    powers = iterates(seed, 9)
                    counts = [0] + [tau(points) for points in powers[1:]]
                    for h, observed in enumerate(counts[1:], 1):
                        layers = [(t + length - 1) // length
                                  for t in range(1, min(q - 1, length * h) + 1)]
                        expected = h * h + 2 * sum(comb(h - j + 2, 2) for j in layers)
                        assert observed == expected
                        gap = observed - h * h * counts[1]
                        if q == 2 * length + 1:
                            assert gap == 0
                        else:
                            assert gap >= (h - 1) * (h - 2)
                            if q == 2 * length + 2:
                                assert gap == (h - 1) * (h - 2)
                        if h >= 2:
                            increase = observed * (h - 1) ** 2 - counts[h - 1] * h ** 2
                            assert increase >= 0
                            assert (increase > 0) == (h >= 3 and q > 2 * length + 1)
                        for k in range(1, h):
                            gain = observed - counts[k] - counts[h - k]
                            assert gain >= 0 and gain**2 >= 4 * counts[k] * counts[h - k]
                    examples += 1
    print(f"Checked {examples} triangular strings through nine additions.")


def check_mesh_surplus():
    corners = {(0, 0), (3, 0), (0, 3)}
    other = [(x, y) for x in range(4) for y in range(4 - x) if (x, y) not in corners]
    examples = 0
    for size in range(1, len(other) + 1):
        for selected in combinations(other, size):
            counts = [tau(p) for p in iterates(corners | set(selected), 7)[1:]]
            for h, observed in enumerate(counts, 1):
                gap = observed - h * h * counts[0]
                assert gap >= 0
                if h >= 2 and counts[1] > 4 * counts[0]:
                    assert gap >= (h - 1) ** 2
            examples += 1
    print(f"Checked {examples} subsets of a lattice triangle through seven additions.")


if __name__ == "__main__":
    check_strings()
    check_mesh_surplus()
