"""Find the guaranteed subprogression using exact arithmetic in Z[sqrt(2)]."""
from math import isqrt, lcm

if not __debug__:
    raise RuntimeError('Run with assertions enabled')


def multiply(x, y, modulus=None):
    a, b = x
    c, d = y
    z = a*c+2*b*d, a*d+b*c
    return tuple(i % modulus for i in z) if modulus else z


def power(x, exponent, modulus=None):
    assert exponent >= 0
    z = (1, 0)
    while exponent:
        if exponent & 1:
            z = multiply(z, x, modulus)
        x = multiply(x, x, modulus)
        exponent //= 2
    return z


def nonnegative(a, b):
    if a >= 0:
        return b >= 0 or a*a >= 2*b*b
    return b > 0 and 2*b*b >= a*a


def exponent(p, B):
    j = 0
    while B >= p:
        B //= p
        j += 1
    return j


def period(B):
    M = 2**(2*exponent(2, B)+1)
    for p in range(7, B+1):
        if p % 8 in (1, 7) and all(p % k for k in range(2, isqrt(p)+1)):
            M = lcm(M, (p-1)*p**(2*exponent(p, B)-1))
    return M


def starter(M):
    v = 0
    while M % 7 == 0:
        M //= 7
        v += 1
    for a in (v+1, v+2):
        D = 7**a
        alpha = power((3, 1), a)
        for _ in range(a+2):
            p, q = multiply(alpha, alpha)
            if (nonnegative(20*D-7*p, 10*D-7*q)
                    and nonnegative(32*p-20*D, 32*q-10*D)):
                return D, alpha
            alpha = multiply(alpha, (-1, 1))
    raise AssertionError('No normalized starter found')


def center_numerator(r, alpha, modulus=None):
    a, b = alpha
    x, y = multiply((a, -b), power((1, 1), r+1, modulus), modulus)
    return x*x + 2*y*y


def subprogression(r0, M):
    D, alpha = starter(M)
    s = lcm(M, 6*(D//7))
    n = 2*D*D
    b = center_numerator(r0, alpha, n) % n
    step = (center_numerator(r0+s, alpha, n)-b) % n
    slope, rem = divmod(step, 2*D)
    assert rem == 0
    t = (-((b+D)//(2*D)) * pow(slope, -1, D)) % D or D
    r = r0 + s*t
    for i in (r, r+s*D):
        c = center_numerator(i, alpha, n) % n
        assert min(c, n-c) <= D
    return r, s*D, D, alpha


def direct(r, D, alpha):
    K, H = multiply(alpha, power((1, 1), r))
    m = (center_numerator(r, alpha) + D*D)//(2*D*D)
    n = (power((1, 1), 2*r+1)[1]-1)//2
    assert min(K, H, m) > 0 and abs(K*K - 2*H*H) == D
    assert 2*n*n < m*K*K < 2*(n+1)**2 and n*n < m*H*H < (n+1)**2
    return m


if __name__ == '__main__':
    for B in (7, 10, 20, 50, 100, 500, 1000, 5000):
        M = period(B)
        r, step, D, alpha = subprogression(1, M)
        assert M < r <= 1 + 49*M*B*B and B < D <= 7*B*B
        assert (r-1) % M == 0
        if B <= 10:
            direct(r, D, alpha)
            print(f'B={B}, r={r}, D={D}, exact integer witness verified')
        else:
            print(f'B={B}, r has {r.bit_length()} bits, D={D}, trace certificate verified')
    r, M = 0, 1
    witnesses = []
    for _ in range(3):
        r, M, D, alpha = subprogression(r, M)
        witnesses.append((D, alpha))
        if r <= 200000:
            values = {direct(r, *witness) for witness in witnesses}
            assert len(values) == len(witnesses)
            print(f'r={r}, {len(values)} distinct multipliers checked directly')
