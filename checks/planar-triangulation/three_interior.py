"""Exact comparisons for the three-interior-site theorem. Run with Python 3."""


def relaxed_masses(t, maximum, degree):
    """Maximum mass consistent with the charged layers at each budget."""
    cap = min(2 * t - 7, degree)
    first_capped = cap - t + 4
    values = [0] * (maximum + 1)
    for budget in range(t - 2, maximum + 1):
        best = 0
        if budget - cap >= first_capped:
            best = budget - cap + values[budget - cap]
        for mass in range(1, first_capped):
            charge = t - 4 + mass
            tail = budget - charge
            if tail >= mass:
                best = max(best, mass + values[tail])
        values[budget] = best
    return values


def excludes_at(q, t, y, h):
    x = y + t - h
    imax = q(y)
    nmin = (2 * y - h) ** 2 // (4 * t) + 3 - imax
    assert nmin > 0
    if imax < 3 or nmin > q(x):
        return True
    gain_max = imax + y - nmin
    return gain_max < 2 or 2 * nmin > gain_max * (gain_max - 1)


def periodic_regime(t):
    threshold = 3 * t
    table = relaxed_masses(t, threshold + t - 1, t)

    def q(gain):
        if gain < threshold:
            return table[gain]
        periods, residue = divmod(gain - threshold, t)
        base = threshold + residue
        return table[base] + periods * base + t * periods * (periods - 1) // 2

    # In a given residue the capped candidate remains equal to q(g).
    # Each uncapped candidate falls a further (t-4+u) below q(g) per period.
    for gain in range(threshold + t, threshold + 2 * t):
        candidates = [gain - t + q(gain - t)]
        candidates.extend(u + q(gain - (t - 4 + u)) for u in (1, 2, 3))
        assert q(gain) == max(candidates), (t, gain)

    finite = polynomials = 0
    for h in range(1, 5):
        for y in range(t - 2, threshold):
            assert excludes_at(q, t, y, h), (t, y, h)
            finite += 1
        for a in range(threshold, threshold + t):
            x = a + t - h
            nmin = (2 * a - h) ** 2 // (4 * t) + 3 - q(a)
            assert nmin > 0
            if nmin > q(x):
                continue
            z = q(a) + a - nmin
            constant = 2 * nmin - z * (z - 1)
            linear = 2 * x - t - 2 * z * h + h
            quadratic = t - h * h
            assert constant > 0 and linear >= 0 and quadratic >= 0, (t, a, h)
            polynomials += 1
    return finite, 4 * t, polynomials


def large_degree_regime(t):
    table = relaxed_masses(t, 4 * t, max(t, 2 * t - 16))
    finite = 0
    for h in range(1, 5):
        for y in range(t - 2, 3 * t):
            assert excludes_at(table.__getitem__, t, y, h), (t, y, h)
            finite += 1
    return finite


def finite_case(q, t, y, h):
    x = y + t - h
    v = (2 * y - h) ** 2 // (4 * t) + 3
    nmin = v - q[y]
    imin = max(3, v - q[x])
    z = q[y] + y - nmin
    if imin > q[y] or nmin > q[x]:
        return 0, 0
    first_pass = second_pass = 0
    for r in range(3, z // 2 + 1):
        if 3 * r * x < 6 * nmin + (t - 4) * r * (r + 2):
            continue
        first_pass += 1
        for s in range(1, r - 1):
            if 3 * s * y >= 6 * imin + (t - 4) * s * (s + 2):
                second_pass += 1
    return first_pass, second_pass


def check_three_rows():
    finite = classes = quadratics = transient = 0
    for t in range(8, 17):
        start = 12 * t
        q = relaxed_masses(t, start + 3 * t, t)
        # The proof of the all-y periodic recurrence is checked in periodic_regime.
        # Verify every overlapping table value against the larger cutoff here.
        assert all(q[g + t] == q[g] + g for g in range(3 * t, len(q) - t))
        for h in range(1, 5):
            for y in range(t - 2, start):
                first, second = finite_case(q, t, y, h)
                assert second == 0, (t, h, y)
                finite += 1
                transient += first
            for a in range(start, start + t):
                classes += 1
                x = a + t - h
                v = (2 * a - h) ** 2 // (4 * t) + 3
                n = v - q[a]
                if n > q[x]:
                    continue
                z = q[a] + a - n
                # At y=a+jt, n_min=n+j*x+t*j*(j-1)/2, z_max=z+j*h, x_j=x+jt.
                # The derivative of 3rx_j-(t-4)r(r+2) at r=z_max/2.
                assert 3 * x - (t - 4) * (z + 2) >= 0
                assert 3 * t - (t - 4) * h >= 0
                # 24*n_min-6*x_j*z_max+(t-4)*z_max*(z_max+4).
                constant = 24 * n - 6 * x * z + (t - 4) * z * (z + 4)
                linear = (
                    12 * (2 * x - t)
                    - 6 * (x * h + t * z)
                    + (t - 4) * (2 * z * h + 4 * h)
                )
                quadratic = 12 * t - 6 * t * h + (t - 4) * h * h
                assert constant > 0 and linear >= 0 and quadratic >= 0, (t, a, h)
                quadratics += 1
    print(f"{finite} finite collinear budget cases passed.")
    print(f"{transient} initially surviving row choices excluded by interior-row test.")
    print(
        f"{classes} infinite classes passed, including {quadratics} quadratic comparisons."
    )


def check_collinear_large_degree():
    cases = 0
    for t in range(8, 162):
        table = relaxed_masses(t, 4 * t, max(t + 1, 2 * t - 16))
        for h in range(1, 5):
            for y in range(t - 2, 3 * t):
                i = table[y]
                min_n = (2 * y - h) ** 2 // (4 * t) + 3 - i
                assert i < 3 or min_n > table[y + t - h] or min_n + 6 > i + y, (t, h, y)
                cases += 1
    print(f"{cases} finite collinear cases passed (area at least t+1).")


def main():
    if not __debug__:
        raise RuntimeError("Run the certificate with Python assertions enabled.")
    finite = 0
    classes = 0
    polynomials = 0
    for t in range(8, 17):
        count, residues, quadratics = periodic_regime(t)
        finite += count
        classes += residues
        polynomials += quadratics
    for t in range(17, 162):
        finite += large_degree_regime(t)
    print(f"{finite} finite triangle budget cases passed.")
    print(
        f"{classes} infinite triangle residue classes passed, including {polynomials} quadratic comparisons."
    )

    check_collinear_large_degree()
    check_three_rows()


if __name__ == "__main__":
    main()
