"""Verify the variable Pell families and density bounds without floating point."""
import json
from collections import defaultdict
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions enabled')


def pell(n, modulus=None):
    """Left-to-right binary exponentiation from the Pell doubling formulas."""
    x, y = 1, 0
    for digit in bin(n)[2:]:
        x, y = x*x+2*y*y, 2*x*y
        if digit == '1':
            x, y = x+2*y, x+y
        if modulus:
            x, y = x % modulus, y % modulus
    return x, y


def numerator(J, a, b, d, modulus=None):
    return (J+1)*(-b)**J + 2*sum(
        (j+1)*(-b)**j*a**(J-j)*pell((J-j)*d, modulus)[0] for j in range(J))


def verify(M, N, J, a, b, d, e):
    assert 2 <= J <= 20 and 0 < abs(b) < a <= 21 and a % 2 == b % 2 == 1
    assert 200 <= d and d % 2 == 0 and abs(e) <= 15 and e % 2 == 1
    assert 1 < N < M and 2*N+1 == (J+1)*d+e
    R, remainder = divmod(2*M, J+1)
    assert remainder == 0 and R % 2 == 0 and d < R
    assert pell(R, a**(J+1)) == (1, 0)
    assert numerator(J, a, b, d, a**(J+2)) % a**(J+2) == 0
    L = Q(1414213562373095, 10**15)
    U = L + Q(1, 10**15)
    assert L*L < 2 < U*U
    X, Y = pell(abs(e))
    assert X*X-2*Y*Y == -1
    wmin = L*Y+(X if e > 0 else -X)
    wmax = U*Y+(X if e > 0 else -X)
    assert 0 < wmin < wmax
    q = Q(abs(b), a)
    C = abs(J*q**(J-1)-(J+2)*q**(J+1))
    assert 4*L*wmin - wmax**2*C - 2*q > Q(1, 10**6)


def direct(M, N, J, a, b, d, e):
    """Extra check of both strict inequalities on manageable first terms."""
    A = (J+2)*d//2 + e
    x, y = pell(A)
    p, q = pell(A-d)
    K, rk = divmod(a*x+b*p, 2)
    H, rh = divmod(a*y+b*q, 2)
    m, rm = divmod(numerator(J, a, b, d), a**(J+2))
    n, rn = divmod(pell(2*N+1)[1]-1, 2)
    assert rk == rh == rm == rn == 0 and min(K, H, m) > 0
    assert 2*n*n < m*K*K < 2*(n+1)**2
    assert n*n < m*H*H < (n+1)**2


def intersection(a, m, b, n):
    g = gcd(m, n)
    if (b-a) % g:
        return None
    q = n//g
    return a + m*((b-a)//g*pow(m//g, -1, q) % q)


def complement(a, m, groups):
    # Inclusion-exclusion across moduli. Distinct classes of one modulus
    # are disjoint and hence never appear in the same intersection.
    result = Q(1, m)
    for i, (n, residues) in enumerate(groups):
        for b in residues:
            v = intersection(a, m, b, n)
            if v is not None:
                result -= complement(v, lcm(m, n), groups[i+1:])
    return result


rows = json.loads(Path(__file__).with_name('residues.json').read_text())
assert all(len(row) == 7 and all(type(x) is int for x in row) for row in rows)
assert len(rows) == len({(r[0], r[1]) for r in rows}) == 582
groups = defaultdict(list)
tail, tested = Q(0), 0
for row in rows:
    verify(*row)
    M, N, J, a, b, d, e = row
    if d <= 10000:
        direct(*row)
        tested += 1
    if M <= 10**12:
        groups[M].append(N)
    else:
        tail += Q(1, M)
lower = 1 - complement(0, 1, sorted(groups.items()))
assert Q('0.00115936839') < lower <= lower+tail < Q('0.00115936842')
print(len(rows), 'distinct certified progressions')
print(tested, 'first terms verified directly with exact integers')
print('Density from moduli up to 10^12 =', lower)
print('Full density is strictly between 0.00115936839 and 0.00115936842')
