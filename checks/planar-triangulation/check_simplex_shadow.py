"""Independently check the lex shadows with binomial expansions and integer square roots."""
from bisect import bisect_right
from math import comb, isqrt
from simplex_shadow import simplex_shadows

limit = 4095
# Each number has exactly one greedy binomial expansion of order 3.
# To compute the one-step simplex shadow, increment the tops of the
# positive used terms (an empty tail contributes nothing).
values = {d: [comb(u, d) for u in range(limit + 3)] for d in [1, 2, 3]}
def lifted(n):
    size = 0
    for d in [3, 2, 1]:
        if n == 0:
            break
        top = bisect_right(values[d], n) - 1
        n -= values[d][top]
        size += values[d][top+1]
    assert n == 0
    return size

f = list(map(lifted, range(limit+1)))
grid = simplex_shadows(limit)
assert f == grid
checks = 0
margin, minimizing = 10**20, []
for n in range(3, limit+1):
    for j in range(n-2):
        tau = n + j - 2
        x = 12*tau
        ceiling_radical = 1 + isqrt(x-1)
        margin_new = f[n]+max(n,f[j])-2 - (tau+3+ceiling_radical)
        assert margin_new >= 0
        if margin_new < margin:
            margin, minimizing = margin_new, []
        if margin_new == margin:
            minimizing.append((n,j))
        checks += 1
print("all sizes 0..4095 match lex-product enumeration")
print(checks, "integer ceilings checked; minimum integer margin", margin, "at", minimizing[:50])
