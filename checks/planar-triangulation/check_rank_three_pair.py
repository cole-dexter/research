"""Arithmetic and selected literal sumsets for the two rank-three summands theorem."""
from fractions import Fraction as Q


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def constants():
    for r, low, sqrt_hi, slope in (
        (4, Q(72, 25), Q(2), Q(19, 8)),
        (5, Q(3107, 1000), Q(161, 72), Q(99, 40)),
    ):
        require(low ** 3 < 6 * r, "lower cube-root bound")
        require(sqrt_hi ** 2 >= r, "upper square-root bound")
        growth_lower = (3 * low ** 2 + 3 * low + 1) / 6
        require((growth_lower - 1) / sqrt_hi > slope, "three-dimensional gain")
    slope = Q(59, 25)
    for a in (Q(1, 4), Q(1)):
        twice_sqrt_a = 1 if a == Q(1, 4) else 2
        require(9 * (1 + a) < (slope + twice_sqrt_a) ** 2, "endpoint in interior density")
    require(Q(1, 72) < Q(19, 8) - slope, "moderate ratio")
    require(Q(9, 80) < Q(99, 40) - slope, "large ratio")
    require(Q(20, 9) ** 2 < 5 < Q(9, 4) ** 2, "square-root bounds on 5")
    require(45 / Q(4) < Q(29, 8) ** 2, "small interior density")


def literal_shadow(M):
    # Before (and including) weight 2M-1 all triples satisfy y+z<=1.
    # Generate instead a larger box, sort explicitly, and add each point.
    candidates = [(x, y, z) for x in range(2 * M + 1)
                  for y in range(3) for z in range(3)]
    candidates.sort(key=lambda v: (v[0] + M * (v[1] + v[2]), *(-c for c in v)))
    simplex = [(x, 0, 0) for x in range(M + 1)] + [(0, 1, 0), (0, 0, 1)]
    sums = set()
    for q, (x, y, z) in enumerate(candidates[:4 * M], 1):
        sums.update((x + a, y + b, z + c) for a, b, c in simplex)
        if q <= M + 1:
            expected = M + 3 * q
        elif q == M + 2:
            expected = 4 * M + 5
        else:
            h = q - M - 3
            j, e = divmod(h, 3)
            s0, s1, s2 = (j + (k < e) for k in range(3))
            expected = 4 * M + 6 + 3 * s0 + 2 * s1 + s2
        require(len(sums) == expected, f"literal shadow M={M}, q={q}")
        if q >= M:
            require(len(sums) >= 2 * (q + M), "middle-range lower bound")
    return 4 * M


if __name__ == "__main__":
    constants()
    count = sum(literal_shadow(M) for M in range(1, 65))
    print(f"All rational comparisons passed. Verified {count} literal compressed sumsets (1 <= M <= 64).")
