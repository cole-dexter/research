"""Exact polynomial coefficient checks for first-loss-wedge.md; standard library."""
from fractions import Fraction as F
from itertools import combinations
from math import comb


def swaps(negative):
    return [sum((-1)**len(set(s)&set(range(negative))) for s in combinations(range(4),j))
            for j in range(5)]


def main():
    assert swaps(4) == [1,-4,6,-4,1]
    assert swaps(3) == [1,-2,0,2,-1]
    z = [F(2), -F(8,3), F(23,27)]
    zp = [-F(4), F(16,3), -F(58,27)]
    # Each residual is affine in tau; two evaluations prove the identities.
    for tau in (F(0), F(2)):
        alpha = (2-tau)/3
        rem = [(tau+alpha)*v+(1-alpha)*w for v,w in zip(z,zp)]
        assert rem == [0,0,-F(4,27)*(1+tau)]
    exact = [F(3*j*comb(4,j)*(-1)**(j-1),3**j) for j in range(1,5)]
    assert exact == [4,-4,F(4,3),-F(4,27)]
    print("Two commuting-swap shadow bounds, four click coefficients and three exact cancellations verified.")
    print("4 r sqrt(3+r²) <= 3+r² iff 15 r² <= 3, i.e. sigma_2/sigma_1 <= 1/sqrt(5).")


if __name__ == '__main__':
    main()
