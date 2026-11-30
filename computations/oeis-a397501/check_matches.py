from math import comb
from pathlib import Path
import sys

hits = 0
for line in Path(sys.argv[1]).read_text().splitlines():
    if not line.startswith("match "):
        print(line)
        continue
    n, mode, *ind = map(int, line.split()[1:])
    weights = [comb(n, j) for j in range((n + 1) // 2)]
    chosen = [
        1 if (j % 2 if mode == 0 else ((j + (mode == 2)) % 4 >= 2)) == 0 else -1
        for j in range(len(weights))
    ]
    for i in ind:
        if i >= 0:
            chosen[i] *= -1
    if sum(c * s for c, s in zip(weights, chosen)) == 0:
        hits += 1
        print("exact quarter", n, mode, ind)
print("exact matches", hits)
