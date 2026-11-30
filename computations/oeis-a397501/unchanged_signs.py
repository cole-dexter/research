"""Check the zero-edit baseline for the signed half-row searches."""

from math import comb

modulus = 2**61 - 1
last = 6001
inverse = [0, 1]
for i in range(2, last + 1):
    inverse.append(-((modulus // i) * inverse[modulus % i]) % modulus)
tested = 0
exact_hits = []
for n in range(155, last + 1, 2):
    m = (n - 1) // 2
    sums = [0, 0, 0]
    coefficient = 1
    for i in range(m + 1):
        for mode, negative in enumerate((i % 2, i % 4 >= 2, (i + 1) % 4 >= 2)):
            sums[mode] += -coefficient if negative else coefficient
        coefficient = coefficient * (n - i) * inverse[i + 1] % modulus
    for mode, value in enumerate(sums):
        if value % modulus == 0:
            total = sum(
                (-1 if (i % 2, i % 4 >= 2, (i + 1) % 4 >= 2)[mode] else 1) * comb(n, i)
                for i in range(m + 1)
            )
            if total == 0:
                exact_hits.append((n, mode))
    tested += 3
print(f"unchanged sign patterns: {tested}; exact zero sums: {exact_hits}")
