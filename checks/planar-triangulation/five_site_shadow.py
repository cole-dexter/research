"""Exact finite step in the five-site, two-interior, rank-three theorem."""
from itertools import count


def five_point_shadow(last):
    points = []
    for weight in count():
        # The Gardner--Gronchi order breaks weight ties by descending lex order.
        for x in range(weight, -1, -1):
            if (weight - x) % 2:
                continue
            half = (weight - x) // 2
            for y in range(half, -1, -1):
                points.append((x, y, half - y))
        if len(points) >= last:
            break

    shape = points[:5]
    if shape != [(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0), (0, 0, 1)]:
        raise ArithmeticError("incorrect five-point long simplex")
    shadow = set()
    growth = [0]
    for size, (x, y, z) in enumerate(points[:last], 1):
        shadow.update((x + a, y + b, z + c) for a, b, c in shape)
        growth.append(len(shadow) - size)
    return growth


def main():
    growth = five_point_shadow(25)
    cases = 0
    for n in range(3, 26):
        for interior in range(n - 2):
            y = max(growth[interior], n + 2 - interior)
            mixed = growth[n] + y - 5
            if mixed < 0 or mixed**2 < 20 * (n + interior - 2):
                raise ArithmeticError((n, interior, mixed))
            cases += 1
    if cases != 276:
        raise ArithmeticError("incomplete cardinality range")
    print("G(1),...,G(25):", *growth[1:])
    print(f"{cases} of {cases} cardinality pairs pass")


if __name__ == "__main__":
    main()
