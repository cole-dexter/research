"""Exact no-go for Faisal's two-local-map Choi certificate for every NPT qutrit Werner state."""

from itertools import permutations

# Test vectors and their nonnegative multipliers, in the basis |Alice-in,Bob-in,Alice-out,Bob-out>.
# A denotes J-Q; B denotes the input partial transpose of Q.
PSD_TERMS = [
    (1015620, "A", "+0101 -0110"),
    (40560, "A", "+0001 -1220 -2201"),
    (215640, "A", "+0102 -0120"),
    (54165, "A", "+0102 +0120 +2100"),
    (89415, "A", "+0102 -0120 +2100"),
    (12180, "B", "+1001 -1100 +2002"),
    (103500, "B", "+0001 +1110 -2012"),
    (80160, "B", "+0001 +1110 +2021"),
    (1701000, "B", "+0001 +1110 +2201"),
    (10680, "B", "+0001 +2021 +2210"),
    (156600, "B", "+0001 -2102 +2201"),
]
KERNEL = [
    (373380, "0000", "00"),
    (-3237600, "0001", "01"),
    (512400, "0001", "10"),
    (-3287400, "0010", "01"),
    (979800, "0010", "10"),
    (-1293000, "0012", "12"),
]


def pauli_permutation(index, row, col):
    # Matrix entry of U_pi transposed on Bob's input, plus its transpose.
    if index is None:
        return 0
    wr = row[0] + col[1] + row[2:]
    wc = col[0] + row[1] + col[2:]
    return int(wr == "".join(wc[i] for i in index)) + int(
        wc == "".join(wr[i] for i in index)
    )


def verify(index=None, h=0, k=0, r=0, unit=0):
    # Three times the physical J. unit homogenizes its constant coefficient.
    def matrix(flag, x, y):
        if flag == "B":
            return pauli_permutation(index, y[:2] + x[2:], x[:2] + y[2:])
        f = x == y[2] + y[1] + y[0] + y[3]
        bell = x[1] == x[3] and y[1] == y[3]
        phi = x[0] == y[0] and x[2] == y[2] and bell
        fphi = x[0] == y[2] and x[2] == y[0] and bell
        j3 = (r - h + k) * (x == y) + 3 * h * phi - 3 * k * f - 3 * unit * fphi
        return j3 - pauli_permutation(index, x, y)

    surplus = (
        1369284 * (3 * unit - r)
        + 125888 * (h + 8 * k - r)
        + 568948 * (4 * h + 2 * k - 3 * unit - r)
    )
    left = 3 * (1528632 * unit + surplus)
    for weight, flag, vector in PSD_TERMS:
        signed = [(1 if w[0] == "+" else -1, w[1:]) for w in vector.split()]
        left += weight * sum(
            a * b * matrix(flag, x, y) for a, x in signed for b, y in signed
        )
    right = sum(
        weight * sum(matrix("A", x, i + i + y) for i in "012")
        for weight, x, y in KERNEL
    )
    if left != right:
        raise AssertionError((index, h, k, r, unit, left, right))


if __name__ == "__main__":
    # Coefficientwise identity on the entire real, symmetrized permutation commutant.
    for index in permutations(range(4)):
        verify(index=index)
    for parameter in ["h", "k", "r", "unit"]:
        verify(**{parameter: 1})
    print(
        "28 exact coefficient identities verified; the positivity assumptions imply 0 >= 1528632."
    )
