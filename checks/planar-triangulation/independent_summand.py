"""Exact integer checks for the finite range of the free-summand theorem (Python 3)."""
from itertools import combinations_with_replacement, count


def lex_sizes(k, final):
    """Minimum sizes f_k(0)..f_k(final) of shadows for the k-point simplex."""
    sizes = [0]
    if not final:
        return sizes
    for degree in count():
        for indices in combinations_with_replacement(range(1, k), degree):
            increment = k if not indices else k - indices[-1]
            sizes.append(sizes[-1] + increment)
            if len(sizes) == final + 1:
                return sizes


def cutoff(k):
    d, worst = k - 1, 2 * k - 5
    low, high = 0, 1
    while high ** (d - 2) < (9 * worst) ** d:
        high *= 2
    while high - low > 1:
        mid = (high + low) // 2
        if mid ** (d - 2) >= (9 * worst) ** d:
            high = mid
        else:
            low = mid
    return high


def enough(gain, ta, tb, strict):
    margin = gain - tb
    if margin < 0:
        return False
    square_difference = margin * margin - 4 * ta * tb
    return square_difference > 0 if strict else square_difference >= 0


def verify():
    total = explicit = by_growth = 0
    for k in range(4, 32):
        last = cutoff(k) - 1
        f = lex_sizes(k, last)
        detailed = []
        for n in range(3, last + 1):
            # This case simultaneously covers all i and j, strictly.
            if enough(f[n] - n, 2 * n - 5, 2 * k - 5, strict=True):
                by_growth += (n - 2) * (k - 2)
            else:
                detailed.append(n)
            total += (n - 2) * (k - 2)
        for n in detailed:
            for i in range(n - 2):
                ta = n + i - 2
                base = f[n] + f[i] - 2
                if k >= 8:
                    # Stronger assertion with 2k-5 regardless of interior occupancy.
                    checks = [(base, 2 * k - 5)]
                else:
                    # j=0, and the worst admissible j>0. All positive j give I(C)>=n.
                    checks = [(base, k - 2), (f[n] + max(n, f[i]) - 2, 2 * k - 5)]
                for lower, tb in checks:
                    if not enough(lower - ta, ta, tb, strict=k >= 5):
                        raise ArithmeticError((k, n, i, lower, tb))
                explicit += k - 2
        print(f'k={k:2}, n≤{last:5}, last n requiring the interior bound {max(detailed, default=0)}')
    if total != explicit + by_growth:
        raise ArithmeticError('inconsistent count of covered quadruples')
    print(f'{total:,} quadruples covered: {by_growth:,} by the single-growth bound; '
          f'{explicit:,} by the separated interior bound.')


if __name__ == '__main__':
    verify()
