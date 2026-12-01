"""Verify the small cardinality step using the planar Gardner–Gronchi bound."""


def check_small_sizes():
    count = 0
    least_surplus = None
    for n in range(3, 7):
        for t in range(9, 40):
            # In the only remaining case the filtration already gives d >= n.
            # Gardner–Gronchi 6.6 gives (2d+n)^2 >= 8(t+1)(n-2).
            d = n
            while (2 * d + n) ** 2 < 8 * (t + 1) * (n - 2):
                d += 1
            surplus = d * (d + t) - 2 * t * (n - 1)
            if surplus < 0:
                raise ValueError((n, t, d, surplus))
            count += 1
            least_surplus = surplus if least_surplus is None else min(least_surplus, surplus)
    print(f"{count} parameter pairs; least integer surplus {least_surplus}")


if __name__ == "__main__":
    check_small_sizes()
