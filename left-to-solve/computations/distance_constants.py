"""Rational bounds for the constants in the distance-order paper.

Cole Dexter (@cole-dexter) and GPT-6 via Codex.
Uses only Python's standard library. The inequalities use the geometric
bound on the tail from degree 31 given in the paper.
"""
from fractions import Fraction as F
from math import factorial


def bounds(x):
    assert 0 < x <= 4
    lower = sum(x**i / factorial(i) for i in range(31))
    return lower, lower + x**31 / factorial(31) / (1 - x/32)


def scaled_interval(lower, upper, digits):
    scale = 10**digits
    integer = int(scale*lower)
    assert F(integer,scale) < lower < upper < F(integer+1,scale)
    return f'{integer/scale:.{digits}f} .. {(integer+1)/scale:.{digits}f}'


def verify():
    lo, hi = F('3.59351196944'), F('3.59351196945')
    assert (4-lo)*(bounds(lo)[0]-1) > 4*lo
    assert (4-hi)*(bounds(hi)[1]-1) < 4*hi
    assert lo > F(8,3) and hi < 4
    u = 2 / ((4-lo)*bounds(3*lo/4)[1])
    v = 2 / ((4-hi)*bounds(3*hi/4)[0])
    e, E = bounds(F(1))
    assert E/32 < F('0.30')**2 < u*u
    assert hi**2*(4-lo)/64 < F(1,8)
    print('z  3.59351196944 .. 3.59351196945')
    print('U ', scaled_interval(u, v, 9))
    print('eU', scaled_interval(e*u, E*v, 9))
    assert bounds(F('2.9'))[0]**2 - 1 > 6*2**5
    assert (1 + F('5.8')) / bounds(F('2.9'))[0]**2 < F(1,10)
    print('All rational bounds passed.')


if __name__ == '__main__':
    verify()
