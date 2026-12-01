"""Exact symmetric-power tests for two orientations of the Werner determinant."""

from fractions import Fraction


def direct_test(parameter: Fraction, degree: int) -> Fraction:
    return 1 - 2 * parameter - 2 * parameter / degree


def opposite_test(parameter: Fraction, degree: int) -> Fraction:
    if degree < 2:
        raise ValueError('the determinant has local Plücker degree two')
    keep, swap = 1 - parameter, parameter
    symmetric = (2 + keep**2 + swap**2) / 3
    antisymmetric = keep**2 - swap**2
    constant = (symmetric + antisymmetric) / 2
    linear = (symmetric - antisymmetric) / 2
    first_moment = Fraction(degree + 1, degree)
    second_moment = Fraction(degree + 1, degree - 1)
    return (keep**2 * constant + (keep**2 * linear - swap**2 * constant) * first_moment
            - swap**2 * linear * second_moment)


def main() -> None:
    half = Fraction(1, 2)
    for degree in range(2, 32):
        assert direct_test(half, degree) == -1 / Fraction(degree)
        assert opposite_test(half, degree) == -5 / Fraction(24 * (degree - 1))
    for parameter, direct_lower, opposite_lower in [(Fraction(4979, 10000), 238, 60),
                                                    (Fraction(4999, 10000), 4999, 1251)]:
        for test, threshold in [(direct_test, direct_lower), (opposite_test, opposite_lower)]:
            assert test(parameter, threshold - 1) < 0 <= test(parameter, threshold)
        print(f't={parameter}: required degrees at least {direct_lower} and {opposite_lower}')


if __name__ == '__main__':
    main()
