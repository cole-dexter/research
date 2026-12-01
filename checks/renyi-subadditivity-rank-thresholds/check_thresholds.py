"""Exact finite examples for same-order Rényi subadditivity.

For a positive rational order p/q, an integer q-th root encloses each
rational probability raised to p/q between consecutive multiples of 2^-224.
All sign and equality tests use integers or fractions from the standard library.
"""

from fractions import Fraction as F
from functools import cache
from itertools import product

BITS = 224
SCALE = 1 << BITS


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def root_floor(n, degree):
    if n < 2 or degree == 1:
        return n
    lo, hi = 0, 1 << ((n.bit_length() + degree - 1) // degree)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**degree <= n:
            lo = mid
        else:
            hi = mid
    return lo


@cache
def power_bounds(x, order):
    p, q = order.numerator, order.denominator
    upper_numerator = x.numerator**p << (BITS * q)
    divisor = x.denominator**p
    k = root_floor(upper_numerator // divisor, q)
    exact = k**q * divisor == upper_numerator
    return F(k, SCALE), F(k + int(not exact), SCALE)


def mass_bounds(spectrum, order):
    require(sum(spectrum) == 1 and min(spectrum) >= 0, 'invalid spectrum')
    intervals = [power_bounds(x, order) for x in spectrum]
    return tuple(map(sum, zip(*intervals)))


def entropy_excess(joint, left, right, order):
    """Sign of H_order(joint) - H_order(left) - H_order(right)."""
    require(order > 0 and order != 1, 'invalid finite test order')
    jlo, jhi = mass_bounds(joint, order)
    llo, lhi = mass_bounds(left, order)
    rlo, rhi = mass_bounds(right, order)
    if jlo > lhi * rhi:
        sign = 1
    elif jhi < llo * rlo:
        sign = -1
    elif jlo == jhi == llo * rlo == lhi * rhi:
        sign = 0
    else:
        raise ArithmeticError('inconclusive interval')
    return sign if order < 1 else -sign


def partial_traces(rho):
    # Lexicographic two-qubit basis (00, 01, 10, 11).
    left = [[sum(rho[2*i+k][2*j+k] for k in range(2)) for j in range(2)] for i in range(2)]
    right = [[sum(rho[2*k+i][2*k+j] for k in range(2)) for j in range(2)] for i in range(2)]
    return left, right


def diagonal(mat):
    require(all(i == j or v == 0 for i, row in enumerate(mat) for j, v in enumerate(row)),
            'matrix was not diagonal')
    return [row[i] for i, row in enumerate(mat)]


def table_marginals(table):
    rho = [[x if i == j else 0 for j in range(4)] for i, x in enumerate(table)]
    return tuple(map(diagonal, partial_traces(rho)))


def check_original_protocol():
    amplitudes = [(0, 0, 0, 10), (1, 1, 0, 1), (2, 0, 1, 1), (3, 1, 1, 1)]
    norm = sum(d*d for _, _, _, d in amplitudes)
    rho = [[F(0) for _ in range(4)] for _ in range(4)]
    for (a,b,c,x), (u,v,w,y) in product(amplitudes, repeat=2):
        if a == u:
            rho[2*b+c][2*v+w] += F(x*y, norm)
    actual = diagonal(rho)
    left, right = map(diagonal, partial_traces(rho))
    require(actual == [F(100,103), F(1,103), F(1,103), F(1,103)], 'joint spectrum')
    require(left == right == [F(101,103), F(2,103)], 'protocol marginals')
    require(entropy_excess(actual, left, right, F(1,2)) == 1, 'protocol was not excessive')
    print('Zuppardo Eq. (17): exact positive log-negativity excess at order 1/2.')


def check_rank_four():
    orders = [F(1,16), F(1,4), F(1,2), F(3,4), F(15,16), F(31,32)]
    e = F(1,2**16)
    for alpha in orders:
        table = [F(4,9)+e, F(2,9)-e, F(2,9)-e, F(1,9)+e]
        left, right = table_marginals(table)
        require(left == right == [F(2,3), F(1,3)], 'marginals changed')
        require(entropy_excess(table, left, right, alpha) == 1, str(alpha))
    print('Rank four, fixed marginals: exact violations at orders', ', '.join(map(str, orders)))


def check_rank_three():
    orders = [F(33,32), F(9,8), F(3,2), F(2), F(3), F(5)]
    e = F(1,2**60)
    for alpha in orders:
        table = [1-2*e,e,e,F(0)]
        require(entropy_excess(table, *table_marginals(table), alpha) == 1, str(alpha))
    for j in range(1,64):
        t = F(j,128)
        table = [1-2*t,t,t,F(0)]
        left, right = table_marginals(table)
        purity = lambda v: sum(x*x for x in v)
        require(purity(left)*purity(right)-purity(table) == 2*t*t*(1-4*t+2*t*t),
                'rank-three purity threshold')
    print('Rank three, L-shaped table: exact violations at orders', ', '.join(map(str, orders)))
    print('Rank-three purity factorization matched at 63 rational parameters.')


def check_rank_two():
    orders = [F(33,16), F(9,4), F(5,2), F(3), F(4), F(8)]
    t = F(1,2**48)
    rho = [[1-t,0,0,0], [0,t/2,t/2,0], [0,t/2,t/2,0], [0,0,0,0]]
    eigenpairs = [(1-t,(1,0,0,0)), (t,(0,1,1,0)), (0,(0,1,-1,0)), (0,(0,0,0,1))]
    for eigenvalue, v in eigenpairs:
        require(all(sum(x*y for x,y in zip(row,v)) == eigenvalue*v[i]
                    for i,row in enumerate(rho)), 'W-mixture spectrum')
    left, right = map(diagonal, partial_traces(rho))
    for alpha in orders:
        require(entropy_excess([1-t,t], left, right, alpha) == 1, str(alpha))
    require(max(left)*max(right) > 1-t, 'min-entropy end point')
    for j in range(1,127):
        u = F(j,128)
        j2, j3 = (1-u)**2+u**2, (1-u)**3+u**3
        p2, p3 = ((1-u/2)**2+(u/2)**2)**2, ((1-u/2)**3+(u/2)**3)**2
        require(j2-p2 == u**3*(1-u/4), 'rank-two order two')
        require(p3-j3 == 3*u**2*(4-12*u+3*u*u)/16, 'rank-two order three')
    print('Rank-two W mixture: exact violations at orders', ', '.join(map(str, orders)), 'and infinity.')
    print('Rank-two order-two and order-three factorizations matched at 126 rational parameters.')


if __name__ == '__main__':
    check_original_protocol()
    check_rank_four()
    check_rank_three()
    check_rank_two()
