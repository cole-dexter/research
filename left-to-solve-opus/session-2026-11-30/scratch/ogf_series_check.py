import sys
sys.path.insert(0, '/tmp/claude-0/wf/scratch')
from a277410_weights import compute_A, lean_T
from math import factorial
import sympy as sp
x = sp.symbols('x')
K=3; NN=14
A,_ = compute_A(K); T = lean_T(NN, K)
for k in range(K+1):
    F = sum(sp.Rational(c.numerator,c.denominator)*factorial(m)*x**m/(1-a*x)**(m+1) for (a,m),c in A[k].items())
    s = sp.series(F, x, 0, NN+1).removeO()
    ok = all(sp.Poly(s,x).coeff_monomial(x**n) == sp.Rational(T[(n,k)].numerator, T[(n,k)].denominator) for n in range(NN+1))
    print(k, ok)
