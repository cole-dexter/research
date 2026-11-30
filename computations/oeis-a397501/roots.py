import numpy as np, itertools
from collections import Counter

C = Counter()
with open("roots.txt", "w") as f:
    for w in range(2, 11):
        for inner in itertools.product((-1, 0, 1), repeat=w - 1):
            for last in (-1, 1):
                coeff = (1,) + inner + (last,)
                if sum(abs(x) for x in coeff) < 3:
                    continue
                roots = np.polynomial.polynomial.polyroots(coeff)
                d = np.polynomial.polynomial.polyder(coeff)
                for x in roots:
                    r = x.real
                    if abs(x.imag) > 1e-7 or r < 1.00001 or r > 2.00001:
                        continue
                    slope = sum(t * coeff[t] * r ** (t - 1) for t in range(1, w + 1))
                    if abs(slope) < 1e-4:
                        continue
                    c = sum(
                        (t * (t - 1) * r ** (t - 1) + t * (t + 1) * r**t) * coeff[t]
                        for t in range(1, w + 1)
                    ) / (2 * slope)
                    C[w] += 1
                    print(
                        w,
                        format(r, ".17g"),
                        format(c, ".17g"),
                        ",".join(map(str, coeff)),
                        file=f,
                    )
print(C)
