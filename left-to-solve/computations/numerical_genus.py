"""Exact genus of <a,b,c> and the first Hilbert coefficient of k[[X^a,X^b,X^c]].

No external dependencies. Run this file to reproduce the checks.
"""

from heapq import heappop, heappush
from math import gcd


def floor_sum(n, modulus, slope, offset=0):
    """Sum floor((slope*i+offset)/modulus) over 0 <= i < n, signed coefficients."""
    total = 0
    while True:
        q, slope = divmod(slope, modulus)
        total += q * (n * (n - 1) // 2)
        q, offset = divmod(offset, modulus)
        total += q * n
        y = slope * n + offset
        if y < modulus:
            return total
        n, offset = divmod(y, modulus)
        slope, modulus = modulus, slope


def first_positive(limit, prefix):
    """First t in 1..limit with prefix(t)>0, given a nondecreasing prefix."""
    lo, hi = 0, limit
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if prefix(mid) > 0:
            hi = mid
        else:
            lo = mid
    return hi


def congruence(a, b, c):
    """b*i == c*j mod a iff i=d*t and j == h*t mod p."""
    d = gcd(a, c)
    p = a // d
    h = (b * pow(c // d, -1, p)) % p if p != 1 else 0
    return d, p, h


def axis(a, b, c, strict):
    """First i>0 with b*i == c*j mod a and b*i >= (or >) c*j for some j>=0."""
    d, p, h = congruence(a, b, c)
    slope = c * h - b * d
    delta = 0 if strict else 1

    def prefix(n):
        return (floor_sum(n, p, h, h) -
                floor_sum(n, c * p, slope, slope - delta))

    return d * first_positive(p, prefix)


def shape(a, b, c):
    """Half-open rectangle [0,L) x [0,U) minus the upper right w x z corner."""
    if min(a, b, c) < 1 or gcd(a, b, c) != 1:
        raise ValueError("positive generators with gcd 1 required")
    L = axis(a, b, c, False)
    U = axis(a, c, b, True)
    if L * U == a:
        return L, U, 0, 0
    d, p, h = congruence(a, b, c)

    def prefix(n):
        return (floor_sum(n, p, h, h + U - 1) -
                floor_sum(n, p, h, h))

    t = first_positive((L - 1) // d, prefix)
    x, y = d * t, (-h * t) % p
    w, z = L - x, U - y
    if not (0 < x < L and 0 < y < U and L * U - w * z == a):
        raise ArithmeticError("inconsistent corner")
    return L, U, w, z


def genus(a, b, c):
    """Count nonnegative integers outside the additive semigroup <a,b,c>."""
    L, U, w, z = shape(a, b, c)
    twice_i = L * U * (L - 1) - w * z * (2 * L - w - 1)
    twice_j = L * U * (U - 1) - w * z * (2 * U - z - 1)
    result, remainder = divmod(b * twice_i + c * twice_j - a * (a - 1), 2 * a)
    if remainder or result < 0:
        raise ArithmeticError("inconsistent genus")
    return result


def chern(a, b, c):
    """First Hilbert coefficient, for 0<a<b<c and gcd(a,b,c)=1."""
    if not 0 < a < b < c:
        raise ValueError("expected 0 < a < b < c")
    return genus(a, b, c) - genus(a, b - a, c - a)


def reference_genus(a, b, c):
    """Independent Dijkstra calculation for small test cases only."""
    queue = [(0, 0)]
    best = {0: 0}
    while queue:
        cost, i = heappop(queue)
        if cost != best[i]:
            continue
        for step in (b, c):
            j, new = (i + step) % a, cost + step
            if j not in best or new < best[j]:
                best[j] = new
                heappush(queue, (new, j))
    if len(best) != a:
        raise ArithmeticError("unreachable residue")
    return sum(distance // a for distance in best.values())


def reference_chern(a, b, c):
    """Directly enumerate monomials surviving modulo m^(a+1)."""
    power = a + 1
    order = [-1] * (power * c)
    order[0] = 0
    for x in range(1, len(order)):
        for step in (a, b, c):
            if step <= x and order[x - step] >= 0:
                order[x] = max(order[x], 1 + order[x - step])
    return a * power - sum(0 <= t < power for t in order)


def check():
    count = shared = direct = 0
    for a in range(1, 51):
        for b in range(1, 51):
            for c in range(1, 51):
                if gcd(a, b, c) != 1:
                    continue
                if genus(a, b, c) != reference_genus(a, b, c):
                    raise ArithmeticError((a, b, c))
                count += 1
                if max(gcd(a, b), gcd(b, c), gcd(c, a)) > 1:
                    shared += 1
                if a < b < c <= 25:
                    if chern(a, b, c) != reference_chern(a, b, c):
                        raise ArithmeticError((a, b, c))
                    direct += 1
    print("Genus checks against Dijkstra:", count)
    print("Of these, triples with a noncoprime pair:", shared)
    print("First coefficient checks by direct monomial counting:", direct)
    for triple in [(6, 10, 15), (7, 13, 23), (10**30 + 1, 10**30 + 2, 10**30 + 3)]:
        print(triple, "genus", genus(*triple), "e1", chern(*triple))


if __name__ == "__main__":
    check()
