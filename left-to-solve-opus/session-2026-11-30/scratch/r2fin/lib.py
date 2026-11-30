from fractions import Fraction as Fr
import random

def cpp(p, e):
    """number of cubes mod p^e, p = 2 mod 3 prime (formula); e>=0, cpp(p,0)=1"""
    if e <= 0:
        return 1
    s = 1
    i = 0
    while 3 * i < e:
        k = e - 3 * i
        s += p ** k - p ** (k - 1)
        i += 1
    return s

def cQ(fac):
    r = 1
    for p, e in fac:
        r *= cpp(p, e)
    return r

def val(fac):
    r = 1
    for p, e in fac:
        r *= p ** e
    return r

def delta(fac):
    return val(fac) - cQ(fac)

def F(fac, N):
    u = val(fac)
    return 2 * u - N * delta(fac)

def Ep(p, e):
    r = e % 3
    return {2: p * p + 1, 0: p + 1, 1: p * p + p}[r]

def Dp(p):
    return p * p + p + 1

def cprime(p, e):
    """c(p^{e-3}) with convention c(p^{-1}) = 1"""
    return 1 if e - 3 < 0 else cpp(p, e - 3)

def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for sp in small:
        if n % sp == 0:
            return n == sp
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def primes56(lo, hi):
    return [x for x in range(lo, hi) if x % 6 == 5 and is_prime(x)]
