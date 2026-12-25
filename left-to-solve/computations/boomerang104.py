"""Exclude A256174's (104, 83, 7032571875/6979321856) candidate using the trace polynomial.

Run with Python 3.10 or later, with assertions enabled. All arithmetic is exact.
Columns give the cyclic half-run count, product upper bound, partition pair count,
and counts left after divisibility, independent neighbor and joint neighbor tests.
"""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod

n = 104 * 105
N = n * n
s = 83
L = F(7032571875, 6979321856)
E = N * N * (L + 1/L - 2 - F(s*s, N))
R = n**3 * (L - 1/L - F(2*s, n))
assert 170751 < R - s*E/(2*(N - s*s)) < R < 170753
D3 = 170752
D4 = int(E)
assert D4 == 2307848 and 4*(D4 - s*D3) + s**4 == 49
assert E*E/(2*s*s*(N - s*s)) < 6
H = (E - D4) * N
assert 47686148 < H < 47686149
A, B = F(D4, s*s), H/(s*s)
w = F(89, 4)
assert 2*B/A < A/2 and w < A/2 and w*(A - w) > B
delta = H*N*N
assert delta.denominator == 1
r = int(delta) % N
assert r == 55896750


@cache
def partitions(total, product, m, cap):
    """All nonincreasing m-tuples of positive integers of given sum and product."""
    if not m <= total <= m*cap or product < total - m + 1 or product*m**m > total**m:
        return ()
    if m == 1:
        return ((total,),) if product == total else ()
    return tuple((i,) + tail for i in range(min(total-m+1, cap), (total-1)//m, -1)
                 if product % i == 0 for tail in partitions(total-i, product//i, m-1, i))


def pairs(m, p):
    for a in range(1, isqrt(p)+1):
        if p % a == 0:
            for x in partitions(s, a, m, s):
                for y in partitions(s, p//a, m, s):
                    yield x, y


def mod_test(x, y, p, target, k):
    """Let each x run pick two distinct y runs, ignoring degrees at y."""
    sums = {0}
    for a in x:
        terms = [p//(a*b) % k for b in y]
        if not any(terms):
            continue
        choices = {u+v for u, v in combinations(terms, 2)}
        sums = {(z+t) % k for z in sums for t in choices}
        if len(sums) == k:
            return True
    return target % k in sums


def capacity_test(x, y, p, target):
    """Check the top three coefficients together, still allowing disconnected cycles."""
    if x.count(1) < y.count(1):
        x, y = y, x
    # Start with every x length taken to be 1, then correct for nonunit lengths.
    target = (target - 2*sum(p//b for b in y)) % N
    options = []
    for a in x:
        if a == 1:
            continue
        vals = [p//(a*b) - p//b for b in y]
        options.append([((vals[i]+vals[j]) % N, i, j)
                        for i, j in combinations(range(len(y)), 2)])
    # A suffix table of achievable corrections, initially ignoring degree bounds.
    possible = [{0}]
    for op in options[1:][::-1]:
        increments = {z for z, i, j in op}
        possible.append({(u+v) % N for u in possible[-1] for v in increments})
    deg = [0] * len(y)
    used = []

    def next_digit():
        # Each missing edge is assigned its own temporary unit x endpoint.
        edges = [(i, j) for i, pair in enumerate(used) for j in pair]
        uid = len(used)
        for j in range(len(y)):
            for _ in range(2-deg[j]):
                edges.append((uid, j))
                uid += 1
        weights = [(x[i] if i < len(used) else 1)*y[j] for i, j in edges]
        d = sum(p//v for v in weights)
        # Merge two temporary endpoints to recover each actual unit x vertex.
        # A term thereby lost is p/(y[j]*y[k]) for distinct j,k, divisible by prod(x).
        u = sum(p//(weights[i]*weights[j]) for i, j in combinations(range(len(edges)), 2)
                if edges[i][0] != edges[j][0] and edges[i][1] != edges[j][1])
        shift = N**(len(x)-5) * int(delta)
        assert (shift - p - N*d) % (N*N) == 0
        return (u - (shift - p - N*d)//(N*N)) % gcd(N, prod(x)) == 0

    def walk(t, residue):
        if t == len(options):
            return residue == 0 and next_digit()
        for val, i, j in options[t]:
            need = (residue - val) % N
            if deg[i] >= 2 or deg[j] >= 2 or need not in possible[len(options)-1-t]:
                continue
            deg[i] += 1
            deg[j] += 1
            used.append((i, j))
            if walk(t+1, need):
                return True
            used.pop()
            deg[i] -= 1
            deg[j] -= 1
        return False

    return walk(0, target)


def test(m):
    bound = int(D4 * (w/(m-2))**(m-2))
    count = [0] * 4
    for p in range(r if m == 5 else N, bound+1, N):
        for x, y in pairs(m, p):
            count[0] += 1
            assert m >= 6, (p, x, y)
            target = (r if m == 6 else 0) - p//N
            if target % gcd(N, p//(lcm(*x)*lcm(*y))):
                continue
            count[1] += 1
            if not all(mod_test(x, y, p, target, k) and mod_test(y, x, p, target, k)
                       for k in (169, 49, 25, 64, 9)):
                continue
            count[2] += 1
            if capacity_test(x, y, p, target):
                count[3] += 1
    print(m, bound, *count, flush=True)
    assert count[3] == 0
    partitions.cache_clear()


if __name__ == "__main__":
    for m in range(5, 23):
        test(m)
