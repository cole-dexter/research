from mpmath import mp, mpf, binomial, pi
import sympy
mp.dps=60
X=sympy.symbols('X')
def T(k,b,c):
    # coefficient of x^k in (x^2+bx+c)^k = sum_j C(k,2j) C(2j,j) b^{k-2j} c^j
    from math import comb
    return sum(comb(k,2*j)*comb(2*j,j)*b**(k-2*j)*c**j for j in range(k//2+1))
s=mpf(0)
for k in range(0,200):
    from math import comb
    s+= (4290*k+367)*mpf(comb(2*k,k))*T(k,14,1)*T(k,17,16)/mpf(3136)**k
print('2009.04379 sum', s, 'target', 5390/pi, 'diff', s-5390/pi)
s=mpf(0)
for k in range(0,300):
    from math import comb
    inner=sum(mpf(1)/(2*j+1)**4 for j in range(k))
    s+= mpf(comb(2*k,k))**3/mpf(4096)**k*(9*(42*k+5)*inner+mpf(25)/(2*k+1)**3)
print('2307.03086 sum', s, 'target', mpf(5)/6*pi**3, 'diff', s-mpf(5)/6*pi**3)
