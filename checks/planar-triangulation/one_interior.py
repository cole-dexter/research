"""Check the remaining integer sizes in the one-interior triangulation proof."""

from math import isqrt


def minimum_excess(s, t):
    """Least d >= 0 for which d(d+s) >= 2st."""
    lower = (isqrt(s*s + 8*s*t) - s) // 2
    return lower + (lower*(lower+s) < 2*s*t)


def main():
    examined = by_boundary = by_growth = 0
    for n in range(10, 16):
        a = n - 2
        vertices = (n + 1) // 2
        for t in range(n + 3, 4*n):
            examined += 1
            # The two boundary subsets give mixed gain at least a+t-4.
            if (a+t-4)**2 >= 4*a*t:
                by_boundary += 1
                continue
            d = minimum_excess(n-1, t)
            assert d*(d+n-1) >= 2*(n-1)*t
            assert d == 0 or (d-1)*(d+n-2) < 2*(n-1)*t
            interior = max(n, t - (2*t)//vertices)
            # Total mixed gain is at least d + interior.
            assert (d+interior)**2 >= 4*a*t, (n, t, d, interior)
            by_growth += 1
    print(f"{examined} parameter pairs checked")
    print(f"{by_boundary} covered by the boundary-subset estimate")
    print(f"{by_growth} covered by reversed cardinal growth and interior incidence")
    print("0 unresolved parameter pairs")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this arithmetic check with Python assertions enabled.")
    main()
