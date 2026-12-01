"""Exact finite calculations for the matched parity filter-cone obstruction."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

CHARACTERS = tuple(product(range(3), repeat=3))
ZERO = (0, 0, 0)


def physical_word(logical):
    return (*logical, -sum(logical) % 3)


def negate(v):
    return tuple(-a % 3 for a in v)


def twice_cosine(w, d):
    # 2 Re exp(2 pi i w.d / 3) is an integer.
    return 2 if sum(x * y for x, y in zip(w, d)) % 3 == 0 else -1


def hamming_sign(difference):
    return (-1) ** sum(x != 0 for x in physical_word(difference))


def check_physical_gram():
    for x in CHARACTERS:
        for y in CHARACTERS:
            difference = tuple((b - a) % 3 for a, b in zip(x, y))
            # On matched words <aa| (2I - |Omega><Omega|) |bb> = 2 delta_ab - 1.
            direct = prod(
                2 * int(a == b) - 1 for a, b in zip(physical_word(x), physical_word(y))
            )
            assert direct == hamming_sign(difference)


def fourier_spectrum():
    spectrum = {}
    for w in CHARACTERS:
        twice = sum(hamming_sign(d) * twice_cosine(w, d) for d in CHARACTERS)
        assert twice % 2 == 0
        spectrum[w] = twice // 2
        # Independent physical-coordinate expression using the parity projector.
        multiplicities = [(*w, 0).count(k) for k in range(3)]
        assert 3 * spectrum[w] == sum((-1) ** n * 2 ** (4 - n) for n in multiplicities)
    assert Counter(spectrum.values()) == {11: 1, 8: 6, 2: 8, -4: 12}
    assert spectrum[ZERO] == 11
    return spectrum


def check_three_copy_bounds():
    h_norm_sq_ratios = []
    swap_minima = []
    for signs in product((-1, 1), repeat=3):
        t_transposed = prod(1 - Fraction(s, 2) for s in signs)
        t_squared_transposed = prod(1 - Fraction(s, 4) for s in signs)
        swap_minima.append(t_transposed)
        h_norm_sq_ratios.append(t_squared_transposed / t_transposed)
    assert min(swap_minima) == Fraction(1, 8)
    assert max(h_norm_sq_ratios) == Fraction(27, 8)
    assert max(prod(ev) for ev in product((1, Fraction(-1, 2)), repeat=3)) == 1


def explicit_separator(spectrum):
    weights = {w: 27 - value for w, value in spectrum.items()}
    for w in CHARACTERS:
        # Sum of dephased signed two-word zero profiles, apart from a common factor.
        assert 2 * weights[w] == sum(
            2 - hamming_sign(d) * twice_cosine(w, d) for d in CHARACTERS
        )
    assert sum(weights[w] * spectrum[w] for w in CHARACTERS) == 0
    assert sum(weights.values()) == 702

    character = next(w for w in CHARACTERS if spectrum[w] == -4)
    pair = (character, negate(character))
    numerator = {w: 51 * weight + int(w in pair) for w, weight in weights.items()}
    assert min(numerator.values()) > 0 and sum(numerator.values()) == 35804
    score = Fraction(sum(numerator[w] * spectrum[w] for w in CHARACTERS),
                     16 * sum(numerator.values()))
    assert score == Fraction(-1, 71608)
    return score


def integral_palette():
    # Zero outside a syndrome; 2I-d|b><b| in d=3,9,27; separate endpoint factors.
    palette = {0, 2, -1, -7, -25}
    for copies in (1, 2, 3):
        palette.update((-1) ** m * 2 ** (copies - m) for m in range(copies + 1))
    palette.update(a * b for a in (2, -7) for b in (2, -1))  # C^9 tensor C^3
    assert min(palette) == -25 and all(a == 0 or a % 11 != 0 for a in palette)
    return sorted(palette)


def main():
    check_physical_gram()
    spectrum = fourier_spectrum()
    check_three_copy_bounds()
    print("Physical Gram entries checked:", len(CHARACTERS) ** 2)
    print("Matched spectrum:", sorted(Counter(spectrum.values()).items()))
    print("Three-copy swap bounds: 1/8 and 27/8")
    print("Integral generator palette:", integral_palette())
    print("Normalized separator on physical target:", explicit_separator(spectrum))


if __name__ == "__main__":
    main()
