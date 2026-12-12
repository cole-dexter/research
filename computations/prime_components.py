"""Orders of rank-two free metabelian Burnside groups by prime components.

Run with Python 3.10+ in this directory alongside cayley_flows.py.
Use --test to compare against the direct calculation at mixed exponents.
"""
from functools import cache
from math import prod
import sys

from cayley_flows import compute, prime_powers, smith


def norm_relations(q):
    """Rows in (Z/q)[(Z/q)^2] for all translates of q-step norms.

    Use every nontrivial cyclic subgroup, including the smaller
    subgroups whose orbit sums carry the weight q divided by the order.
    """
    seen = set()
    for a in range(q):
        for b in range(q):
            group = frozenset(((i * a) % q, (i * b) % q) for i in range(q))
            if len(group) == 1 or group in seen:
                continue
            seen.add(group)
            scale = q // len(group)
            done = set()
            for i in range(q * q):
                if i in done:
                    continue
                x, y = divmod(i, q)
                coset = {((x + u) % q) * q + (y + v) % q for u, v in group}
                done.update(coset)
                yield dict.fromkeys(coset, scale)
            assert len(done) == q * q


@cache
def data(p, q):
    """p is prime, q a positive power of p. Return two lengths."""
    if p == q:
        return 2 + (p - 1) * (p - 2) // 2, p * (p - 1) // 2
    size, _ = compute(q)
    b = 0
    while size % p == 0:
        size //= p
        b += 1
    assert size == 1
    m = sum(smith(norm_relations(q), q * q, p, q))
    return b, m


def components(n):
    if n < 1:
        raise ValueError("The exponent must be positive")
    for p, q in prime_powers(n):
        b, m = data(p, q)
        yield p, b + ((n // q) ** 2 - 1) * m


def test():
    for n in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24):
        direct = compute(n)[0]
        predicted = prod(p ** v for p, v in components(n))
        assert direct == predicted, (n, direct, predicted)
        print("verified", n, dict(components(n)), flush=True)


if __name__ == "__main__":
    if "--test" in sys.argv:
        test()
    for arg in sys.argv[1:]:
        if arg != "--test":
            print(int(arg), dict(components(int(arg))))
