"""Exact common-Alice example attaining ||T||=2 w(T) in the physical charge block."""
from collections import Counter
from fractions import Fraction
from itertools import product

WORDS = tuple(product(range(3), repeat=3))
alice = {(0,0,0):1, (1,0,0):2}

def coefficient(i, j, cross):
    # Physical shift offset one. Fourier numerator scale is 16*2*81.
    numerator = 0
    for u in WORDS:
        li = alice.get(tuple((a+b)%3 for a,b in zip(i,u)),0)
        rj = alice.get(tuple((a+b)%3 for a,b in zip(j,u)),0)
        if not li*rj: continue
        shifts = (*u,-sum(u))
        for v in WORDS:
            clocks = (*v,0)
            for k in range(3):
                hits = sum((s+1)%3==0 and (z+k-sum(v))%3==0 for s,z in zip(shifts,clocks))
                phase = (cross*k + sum(a*(b-c) for a,b,c in zip(v,j,i)))%3
                numerator += li*rj*(16,-8,4,-2,1)[hits]*(3*(phase==0)-1)
    # Clock inversion (k,v)->(-k,-v) cancels the imaginary part.
    return Fraction(numerator,2592)

def main():
    D = {(i,j):48*coefficient(i,j,0) for i in WORDS for j in WORDS}
    K = {(i,j):48*coefficient(i,j,1) for i in WORDS for j in WORDS}
    active = ((0,1,1),(1,1,1),(2,1,1))
    assert all(D[i,j]==0 for i in active for j in WORDS if i!=j)
    assert [D[i,i] for i in active]==[54,30,36]
    assert {ij:value for ij,value in K.items() if value} == {
        (active[1],active[0]):-12,(active[1],active[2]):-12}
    # Each of D's nine coset blocks is strictly positive by the leading minors.
    for a,b in product(range(3),repeat=2):
        i,j,k=((t,a,b) for t in range(3))
        assert D[i,j]==D[j,i] and D[i,k]==D[k,i] and D[j,k]==D[k,j]
        assert D[i,i]>0 and D[i,i]*D[j,j]>D[i,j]**2
        assert (D[i,i]*D[j,j]*D[k,k]+2*D[i,j]*D[j,k]*D[k,i]
                -D[i,i]*D[j,k]**2-D[j,j]*D[i,k]**2-D[k,k]*D[i,j]**2)>0
    assert all(D[i,j]==0 for i in WORDS for j in WORDS if i[1:]!=j[1:])
    norm_squared = Fraction(144,30)*(Fraction(1,54)+Fraction(1,36))
    assert norm_squared == Fraction(2,9)
    print("Normalized cross block is square-zero, norm squared 2/9, numerical radius squared 1/18.")

def check_envelope_obstruction():
    """Exact atom counts for two Fourier-product tests of D minus |K|."""
    for offset, clock, total, counts in [
        (0, (0,0,0), 81, {144:18, 468:8, 225:1}),
        (1, (1,0,0), 162, {432:18, 0:6, 324:3}),
    ]:
        hist = Counter()
        actual_total = 0
        for u in WORDS:
            pairs = list(zip((*u,-sum(u)), (*clock,0)))
            spectrum = [(16,-8,4,-2,1)[sum((x+k)%3 == 0 and (y-sum(clock)+offset)%3 == 0
                                          for x,y in pairs)] for k in range(3)]
            actual_total += sum(spectrum)
            a,b,c = spectrum
            hist[a*a + b*b + c*c - a*b - b*c - c*a] += 1
        assert actual_total == total and hist == counts
    print('Both product-test histograms exclude scalar diagonal cross-block envelopes.')


if __name__ == '__main__':
    main()
    check_envelope_obstruction()
