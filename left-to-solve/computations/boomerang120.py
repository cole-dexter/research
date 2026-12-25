"""Generate and screen every candidate through b = 120 for A256174.

The trace bound follows trogus. The alternating-count, covariance, Fourier,
and 19/23 filters follow brennanmceachran's Left to Solve notes of 2026-12-12.
No external data. Use Python 3.10+ with assertions enabled. The final candidate
is tested separately by boomerang104.py.
"""

from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt, prod

S = 2**59


def factors(n):
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            yield p, e
        p += 1
    if n > 1:
        yield n, 1


@cache
def logfloor(p):
    """Enclose S log p by the positive series for 2 S atanh((p-1)/(p+1))."""
    t = F(p-1, p+1)
    z, h = t, F(0)
    for i in range(10000):
        h += 2*S*z/(2*i+1)
        z *= t*t
        if int(h) == int(h + 2*S*z/((2*i+3)*(1-t*t))):
            return int(h)
    raise ValueError(p)


def spectra(b):
    n = b*(b+1)
    f = sorted(factors(n), key=lambda pair: -pair[1])
    min_s = max(p**e for p, e in f)
    if min_s >= b:
        return
    logs = [logfloor(p) for p, e in f]
    mod = logs[0]
    H = b+1

    def half(ii):
        # Each vector gives its log residue and its minimum possible m.
        data = []
        for us in product(*(range(-H*f[i][1], H*f[i][1]+1) for i in ii)):
            residue = sum(u*logs[i] for i, u in zip(ii, us)) % mod
            least = max((-(-abs(u)//(2*f[i][1])) for i, u in zip(ii, us)), default=0)
            data.append((residue, least, us))
        return sorted(data)

    cut = 1 + len(f)//2
    Y = half(range(cut, len(f)))
    X = half(range(1, cut))
    X = [(x-mod, m, l) for x, m, l in X] + X
    xx = [x for x, m, l in X]
    eps = H*sum(e for p, e in f) + 2
    for s in range(min_s, b):
        mmax = min(s, H-s)
        lo = S*s//n - S*s**3//(24*n**3) - eps
        hi = S*s//n + eps
        assert 0 < lo < hi < mod
        for y, mj, r in Y:
            if mj > mmax:
                continue
            a, c = bisect_left(xx, lo-y), bisect_right(xx, hi-y)
            for x, mi, l in X[a:c]:
                if mi > mmax:
                    continue
                d = sum(u*v for u, v in zip(l+r, logs[1:]))
                u0 = (hi-d)//mod
                if abs(u0) > 2*mmax*f[0][1]:
                    continue
                assert lo <= d + u0*mod <= hi
                vec = (u0,) + l + r
                mmin = max(mi, mj, -(-abs(u0)//(2*f[0][1])))
                L = prod(F(p)**u for (p, e), u in zip(f, vec))
                yield s, mmin, mmax, L


def moments(n, s, L):
    """Necessary alternating counts. V is D4/s^4 and U bounds D6/s^6 from above."""
    N = n*n
    E = N*N*(L+1/L-2-F(s*s, N))
    if E < 0 or E > F(s*s*(s*s-1)*N, 12*(N-s*s)):
        return
    R = n**3*(L-1/L-F(2*s, n))
    dmin = R - s*E/(2*(N-s*s))
    emin = E - E*E/(2*s*s*(N-s*s))
    for d3 in range(-(-dmin//2)*2, R//1 + 1, 2):
        for d4 in range(max(0, -(-emin//1)), E//1 + 1):
            t = 4*(d4-s*d3) + s**4
            if t < 0 or isqrt(t)**2 != t:
                continue
            v = isqrt(t)
            err = E/n + R - d3
            if d3 < n*v - err:
                continue
            a = (d3+n*v-err)/(2*s**3)
            c = (d3-n*v-err)/(2*s**3)
            if c > 0 and 3*c*c > F(1, 4)-a:
                continue
            V = F(d4, s**4)
            U = (E-d4)*N/s**6
            T = V*V - 2*U*(1-F(s*s, N))
            if T >= 0:
                yield d3, d4, V, U, T


def fourier(V, T, k):
    """Prove infeasibility by subdividing a compact box of Fourier magnitudes."""
    pi = F(31416, 10000)
    # Alternating arctan bounds in Machin's formula.
    atan5 = sum(F((-1)**j, (2*j+1)*5**(2*j+1)) for j in range(5))
    assert 16*atan5 - 4*(F(1, 239)-F(1, 3*239**3)) < pi
    assert V <= F(1, 12)
    a = 2*pi**2*(F(1, 12)-V)
    b = 8*pi**4*T

    def rec(lo, hi):
        if sum((lo[i]/i)**2 for i in range(1, k+1)) > a:
            return 1
        t = F(0)
        for i in range(1, k+1):
            for j in range(1, k+1):
                for r in (abs(i-j), i+j):
                    if r <= k:
                        dist = max(F(0), lo[r]-hi[i]*hi[j], lo[i]*lo[j]-hi[r])
                        t += (dist/(i*j))**2
        if t > b:
            return 1
        ix = max(range(1, k+1), key=lambda i: (hi[i]-lo[i])/i)
        mid = (lo[ix]+hi[ix])/2
        return (1 + rec(lo, hi[:ix]+[mid]+hi[ix+1:])
                  + rec(lo[:ix]+[mid]+lo[ix+1:], hi))

    return rec([F(1)]+[F(0)]*k, [F(1)]*(k+1))


def killing_length(n, p, sign, cap):
    """Minimum length of a block that can annihilate the first coordinate mod p."""
    assert n % p == 0 and (n//p) % p != 0
    h = n//p

    def gen(u, v, a, b, depth):
        for t in range(1, a+1):
            x, y = (sign*t*u+h*v) % p, h*u % p
            if x == 0:
                yield depth+1
            else:
                yield from gen(x, y, b, a-t, depth+1)

    lengths = [d for mode in (0, 1) for d in gen(1, mode, cap, cap, 0)]
    return min(lengths) if lengths else None


def screen(b, s, m, M, L, V, U, T):
    n = b*(b+1)
    if U < V*(V-F(1, 16)):
        return 'fourth moment'
    if (b, s) in [(90, 67), (119, 87)]:
        nodes = fourier(V, T, 2 if b == 90 else 4)
        return f'Fourier, {nodes} nodes'
    if (b, s) == (104, 74):
        assert m == M == 31 and 2*(b+1-s) == 62
        assert L.denominator % 13**62 == 0
        return '13-adic denominator'
    if (b, s) in [(110, 72), (119, 72)]:
        p = 37 if b == 110 else 17
        assert L.numerator % p == 0 or L.denominator % p == 0
        sign = 1 if L.numerator % p == 0 else -1
        assert killing_length(n, p, sign, (s-m)//(p-1)) is None
        return f'no block mod {p}'
    if (b, s) == (114, 97):
        assert m == 16 and L.denominator % 19 == 0 and L.numerator % 23 == 0
        assert killing_length(n, 19, -1, (s-m)//18) == 2
        assert 19*23 > s
        assert killing_length(n, 23, 1, (s-m-18)//22) is None
        return 'incompatible blocks mod 19 and 23'
    return None


def main():
    spectra_count = rows = 0
    survivors = []
    for b in range(1, 121):
        for s, m, M, L in spectra(b):
            spectra_count += 1
            for d3, d4, V, U, T in moments(b*(b+1), s, L):
                rows += 1
                tag = screen(b, s, m, M, L, V, U, T)
                if tag is None:
                    survivors.append((b, s, L))
                print(b, s, m, M, d3, d4, tag or 'check boomerang104.py', flush=True)
    print(spectra_count, 'spectra,', rows, 'rows, survivors', survivors)
    assert survivors == [(104, 83, F(7032571875, 6979321856))]


if __name__ == '__main__':
    main()
