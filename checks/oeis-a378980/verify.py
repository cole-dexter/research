"""Verify the counterexample to the OEIS A378980 conjecture with integer arithmetic.

Run with Python 3.10 or later. Trial division recovers the factorization and
tests every candidate successor. The divisor sum is computed twice.
"""
from itertools import combinations
from math import gcd, isqrt, prod

K = 25_734_745_255_498


def factor(n):
    factors = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        factors.append(n)
    return factors


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def next_prime(p):
    q = p + 1
    while not prime(q):
        q += 1
    return q


def verify():
    factors = factor(K)
    assert factors == [2, 31, 37, 2161, 5_191_247]
    assert all(prime(p) for p in factors) and prod(factors) == K
    successors = [next_prime(p) for p in factors]
    assert successors == [3, 37, 41, 2179, 5_191_253]
    assert len(set(factors)) == len(factors)
    divisors = {prod(s) for r in range(6) for s in combinations(factors, r)}
    assert len(divisors) == 32 and all(K % d == 0 for d in divisors)
    sigma = sum(divisors)
    assert sigma == prod(p + 1 for p in factors) == 40_943_248_386_048
    shift = prod(successors)
    assert shift == 51_479_730_046_137
    divisor = shift - 2 * K
    dividend = shift - sigma
    quotient, remainder = divmod(dividend, divisor)
    common = gcd(K, shift)
    assert quotient == 1029 and remainder == 0 and common == 37 and K != 6
    print(f"k = {K} = " + " * ".join(map(str, factors)))
    print("successor primes =", ", ".join(map(str, successors)))
    print(f"shift(k) = {shift}")
    print(f"sigma(k) = {sigma} (sum of all {len(divisors)} divisors)")
    print(f"shift(k) - 2*k = {divisor}")
    print(f"shift(k) - sigma(k) = {dividend} = {quotient} * {divisor}")
    print(f"gcd(k, shift(k)) = {common}")


if __name__ == "__main__":
    verify()
