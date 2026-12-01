"""Exact checks of Werner anchor and finite-X2-tension moment formulas."""
from fractions import Fraction as Q
from math import comb


def moment(t):
    return (8-(t+3)*Q(2)**(1-t))/((t+1)*(t+2))


def integral(t):
    return sum(Q(comb(t,k)*2, (k+1)*(k+2)) for k in range(t+1))/2**t


def main():
    for t in range(1, 201):
        assert integral(t) == moment(t) < moment(t-1)
        ft = Q(2,3)*moment(t-1)/moment(t)
        assert Q(2,3) < ft <= 1
    weights = [Q(8,27),Q(12,27),Q(6,27),Q(1,27)]
    for x in map(Q, range(5)):
        expected = (1+2*x)/3*((8+x)/9)**3
        assert sum(w*(1+2*x)/3*((2+x)/3)**j for j,w in enumerate(weights)) == expected
    print("Integral checked for degrees 1 through 200; facet simplex identity checked exactly.")
    for t in (1,2,3,4,10,100):
        f = Q(2,3)*moment(t-1)/moment(t)
        print(t, float(f))

if __name__ == '__main__':
    main()
