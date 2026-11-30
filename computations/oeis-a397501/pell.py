from math import isqrt
import sys

sys.set_int_max_str_digits(20000)
F0, F1 = 0, 1
A = set()
B = set()
hits = []


def add(n, label, xs):
    if n < 13 or n % 2 == 0:
        return
    if n % 4 == 1 and isqrt(n + 3) ** 2 == n + 3:
        hits.append((label, "square", n))
    xs.add(n)


for t in range(15000):
    L = 2 * F1 - F0
    if t % 2 == 1 and (L - 6) % 5 == 0:
        add((L - 6) // 5, "three", A)
    F0, F1 = F1, F0 + F1
x, n = 1, 0
for t in range(2200):
    add(n, "p2", B)
    x, n = 3 * x + 8 * n, x + 3 * n
print("family sizes", len(A), len(B))
print("collisions", hits, sorted(A & B)[:6])
print([n for n in sorted(A)[:8]], [n for n in sorted(B)[:8]])
