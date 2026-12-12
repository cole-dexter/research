"""Check the terminal bounds in Paper I by exact symbolic algebra.

Run with Python and SymPy. This file verifies only the stated polynomial identities
and signs, conditional on the geometric row estimates in Section 5.
"""

import sympy as sp


def verify_identity(label, expression):
    if sp.cancel(expression) != 0:
        raise ValueError(f"Failed identity: {label}")
    print(f"PASS  {label}")


def verify_outer_bound():
    s, t, c, q, a, delta, extra, m = sp.symbols("s t c q a delta D m")
    k = (s - t - delta) / 2
    first_strips = k + delta
    first_sides = s - t
    width = q + 2 + m
    w = s * q + a
    x = w + s + 2 + extra
    y = s - 2 - a
    sigma_max = a * y - s * delta * q * (q + 1) - 2 * s * (c - 1) - w * extra
    row_cap = x - first_strips * q - first_sides + 1
    size_cap = row_cap + width * (x - first_strips * width + 1) - t * width * (width + 1) / 2
    bound = (x * (x + s + 2) - s * (2 * size_cap - 2) - sigma_max + x * extra - 2 * y**2) / s
    expected = (
        2 * c - 2 + 4 * delta + 2 * delta * q * (q + 3)
        + m**2 * (s + delta)
        + m * (2 * (s - 3 - a) + t + 4 * delta + 2 * delta * q)
        + 2 * extra**2 / s + extra * ((4 * a + 8) / s - 2 * m + 2 * q - 2)
    )
    verify_identity("untruncated outer bound", bound - expected)
    special = (
        2 * a + 2 * c + 4 + 2 * delta * q * (q + 2) - 2 * t - 2 * k
        + 2 * extra**2 / s + extra * ((4 * a + 8) / s + 2 * q)
    )
    verify_identity("width q+1 before the row corrections", bound.subs(m, -1) - special)
    verify_identity("square retaining the excess", s * m**2 - 2 * m * extra + 2 * extra**2 / s
                    - ((s * m - extra)**2 + extra**2) / s)
    baseline = 2 * a - 6 * c + 2 * delta + 4
    verify_identity("uniform lower bound", special.subs(extra, 0) + 2 * k - 2 * t - baseline
                    - (4 * (2 * c + delta - t) + 2 * delta * (q - 1) * (q + 3)))

    # At effective width q + 1 the row-count cap replaces the estimate
    # for h = 1, regardless of the sign of k - t.
    verify_identity("signed first-level correction",
                    x - first_strips * (q + 1) - t + 1 - row_cap - (k - t))


def verify_inner_bound():
    s, c, t, delta, q, a, extra, deficit = sp.symbols("s c t delta q a D deficit")
    r = (s - t + delta) / 2
    w = s * q + a
    x = w + s + 2 + extra
    n = w - r * q - (c - 1 + deficit)
    size = n + 1 + q * (w - r * q + 1) - t * q * (q + 1) / 2
    penalty = s * delta * q * (q + 1) + 2 * s * (c - 1 + deficit)
    verify_identity("inner shortfall after summing row bounds",
                    s * (2 * size - 2) - x * w
                    - (a * (s - 2 - a) - penalty - w * extra))

    second, length, inner = sp.symbols("c2 n W")
    first = (s - second) / 2
    total = first + second
    verify_identity("distance to the center of the square",
                    s * n - total * w - first * a + penalty / 2
                    - s * ((t - second) * q + delta * q**2) / 2)
    xi = (s * length - total * inner) / (first**2 * length)
    verify_identity("inner envelope evaluated at its maximum",
                    (inner - s * length * (1 + second * xi) / total)**2
                    - s * second * length**2 * xi**2
                    - ((s * length - total * inner) / first)**2)

    gamma, z = sp.symbols("gamma Z")
    y = s - 2 - a
    verify_identity("inner margin with the common factor Y-gamma",
                    (y - gamma) * (a - z / (s - second)) - (a * y - z)
                    - ((a + 2 + gamma - second) * z / (s - second) - a * gamma))
    verify_identity("outer margin with the common factor Y-gamma",
                    y**2 - s * gamma / 2 - (y - gamma)**2
                    - gamma * ((y - gamma) + (y - s / 2)))


def verify_sharp_fraction():
    # Sharpness proposition. P(h,w) has tau(h,w) triangles and 2h+w
    # boundary sites. Synchronizing H's cuts at row h-w attains the
    # mixed area coefficient against every such support.
    k, q, a, h, w, u, f = sp.symbols("k q a h w u f")
    s = 2*k + 1
    n = (k + 1)*q + a
    tau = lambda height, width: 2*height*width - width**2
    mixed = lambda height, width: height + k*width
    verify_identity("synchronized cuts match the trapezoid area ceiling",
                    tau(h + k + 1, w + 1) - s - tau(h, w) - 2*mixed(h, w))
    inner, outer = mixed(n, q), mixed(n+3, q+2)
    t1, t0 = tau(n, q), tau(n+3, q+2)
    middle = t1 + 2*n + q
    y = 2*k - 1 - a
    verify_identity("exact interpolation gap for trapezoids",
                    (u*outer + f*inner)**2 - s*(u**2*t0 + 2*u*f*middle + f**2*t1)
                    - (u*y - f*a)**2)
    L = 2*k - 1
    other = L*q + 2*a
    steps = (k-1)*q + a - 1
    verify_identity("second coordinate at the synchronized stop",
                    (k-1)*other/L - steps - y/L)
    verify_identity("height after whole peels", 2*other - 3*steps - n - 3)
    verify_identity("width after whole peels", other - 2*steps - q - 2)


if __name__ == "__main__":
    verify_inner_bound()
    verify_outer_bound()
    verify_sharp_fraction()
