"""Check the counterexample to Meng's Conjecture 4. Python 3, no packages.

At a node, bit j of sums says that some subset sums to j modulo 72.
The empty subset contributes bit zero. Check the new sums against the
forbidden set BEFORE merging them, so a nonempty zero sum is detected.
"""
N = 72
D = 8
B = {0, 6, 24, 30, 36, 42, 48, 66}
BAD = sum(1 << b for b in B)
MASK = (1 << N) - 1
EXPECTED = [1, 64, 1826, 26622, 156880, 153226, 59896, 2040, 0]


def visit(prefix, sums, counts):
    counts[len(prefix)] += 1
    if len(prefix) == D:
        raise ValueError(f"Unexpected cube: {prefix}")
    for x in range(prefix[-1] if prefix else 0, N):
        shifted = ((sums << x) & MASK) | (sums >> (N - x))
        if not shifted & BAD:
            visit(prefix + (x,), sums | shifted, counts)


def main():
    if not B <= set(range(N)) or N % D or D * (N - len(B)) <= (D - 1) * N:
        raise ValueError("Invalid modulus, dimension or cardinality")
    counts = [0] * (D + 1)
    visit((), 1, counts)
    if counts != EXPECTED:
        raise ValueError(counts)
    print("Valid multisets by length:", counts)
    print("64 > 63 and the set is projective 8-cube-free.")


if __name__ == "__main__":
    main()
