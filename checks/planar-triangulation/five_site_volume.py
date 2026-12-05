"""Certify the small cardinalities by Gardner–Gronchi (2001), Theorem 6.6."""


def growth_lower_bound(size):
    """Return a lower bound for |X+B|-|X| when |X|=size."""
    if size == 0:
        return 0

    # Round the cube root of 3*size down to a multiple of 1/8.
    scaled_cube = 3 * size * 8**3
    lower = 0
    while (lower + 1) ** 3 <= scaled_cube:
        lower += 1
    if not lower**3 <= scaled_cube < (lower + 1) ** 3:
        raise ArithmeticError("invalid cube-root bracket")
    # The actual integer growth is at least (lower/8)^2 + lower/8 + 1/3.
    numerator = 3 * lower**2 + 24 * lower + 64
    return (numerator + 191) // 192


def main():
    growth = [growth_lower_bound(size) for size in range(26)]
    cases = 0
    tight = []
    for size in range(3, 26):
        for interior in range(size - 2):
            interior_gain = max(growth[interior], size + 2 - interior)
            gain_after_five = growth[size] + interior_gain - 5
            slack = gain_after_five**2 - 20 * (size + interior - 2)
            if gain_after_five < 0 or slack < 0:
                raise ArithmeticError((size, interior, gain_after_five, slack))
            if slack == 0:
                tight.append((size, interior))
            cases += 1
    if cases != 276:
        raise ArithmeticError("incomplete cardinality range")
    print("Integer growth lower bounds, |X|=1,...,25:", *growth[1:])
    print(f"Verified {cases} cardinality pairs; zero certified slack at {tight}.")


if __name__ == "__main__":
    main()
