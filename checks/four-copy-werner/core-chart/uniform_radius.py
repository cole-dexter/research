"""Certify a uniform hard-direction Hessian bound with exact fractions."""

from fractions import Fraction as F


def verified_loss(delta, u, endpoint):
    w = 1 + u
    distance_squared = 2 * delta**2 * (1 - delta**2 / 4) / (1 - delta**2 / 2)**2
    if distance_squared > (u / w)**2:
        raise ArithmeticError("radius exceeds chart bound")
    spectral_ratio = max(F(6), 3 / (2 * (1 - endpoint)**3))
    derivative_bound = u + u**2 / 2
    relative_loss = (spectral_ratio * (derivative_bound + derivative_bound**2 + u*w*(1+u**2)/2)
                     + u + w*u + w*u**2)
    if relative_loss >= 1:
        raise ArithmeticError("insufficient hard-direction margin")
    return relative_loss


def main():
    rows = [(F(1, 2), F(31, 1000), F(23, 500)),
            (F(12, 25), F(17, 500), F(51, 1000)),
            (F(47, 100), F(9, 250), F(54, 1000)),
            (F(23, 50), F(3, 80), F(113, 2000)),
            (F(9, 20), F(39, 1000), F(59, 1000))]
    for endpoint, delta, u in rows:
        loss = verified_loss(delta, u, endpoint)
        print(f't≤{endpoint}: δ≤{delta}, hard Hessian margin ≥{1-loss} times 2t(1-t)^3')


if __name__ == '__main__':
    main()
