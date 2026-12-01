"""Check the codimension-80 local rigidity using 15 qutrit tests over Gaussian rationals.

Reduction modulo 101 maps i to 10 and rational denominators 1 and 2 to units.
A rank-80 modular minor is a lower bound on the rank over the complex numbers,
and the known nonzero kernel direction completes the exact determination.
"""

from itertools import combinations

P = 101
IMAG = 10
assert IMAG**2 % P == P - 1


def probes():
    for j in range(3):
        v = [int(k == j) for k in range(3)]
        yield v, v
    for j, k in combinations(range(3), 2):
        for vj, vjc in ((1, 1), (-1, -1), (IMAG, -IMAG), (-IMAG, IMAG)):
            v, vc = [0] * 3, [0] * 3
            v[j] = vc[j] = 1
            v[k], vc[k] = vj, vjc
            yield v, vc


def equations():
    for v, vc in probes():
        norm = sum(x * y for x, y in zip(v, vc)) % P
        proj = [v[i] * vc[j] * pow(norm, -1, P) % P for i in range(3) for j in range(3)]
        complement = [
            (int(i == j) - proj[3 * i + j]) % P for i in range(3) for j in range(3)
        ]
        pivot = next(j for j, x in enumerate(proj) if x)
        for j in range(9):
            if j != pivot:
                row = [0] * 81
                for k, val in enumerate(complement):
                    row[j * 9 + k] = proj[pivot] * val % P
                    row[pivot * 9 + k] = -proj[j] * val % P
                yield row


def rank(rows):
    table = {}
    for row in rows:
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in table:
                inverse = pow(row[j], -1, P)
                table[j] = [x * inverse % P for x in row]
                break
            coeff = row[j]
            row = [(x - coeff * y) % P for x, y in zip(row, table[j])]
    return len(table)


def main():
    rows = list(equations())
    diag = [int(i == j) for i in range(3) for j in range(3)]
    twice_endpoint = [
        2 * int(i == j) - diag[i] * diag[j] for i in range(9) for j in range(9)
    ]
    assert all(sum(a * b for a, b in zip(row, twice_endpoint)) % P == 0 for row in rows)
    assert len(rows) == 120 and rank(rows) == 80
    print("15 plane projections; 120 tangent equations of complex rank 80.")
    print("The unique complex direction is 2I - |vec(I)><vec(I)|.")


if __name__ == "__main__":
    main()
