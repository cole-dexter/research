import sys
sys.path.insert(0, '/tmp/claude-0/wf/scratch')
from a277410_weights import compute_A, lean_T
from fractions import Fraction as Fr
from math import factorial
import sympy as sp

x = sp.symbols('x')
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
A, _ = compute_A(KMAX)
for k in range(KMAX + 1):
    # o.g.f. from exp-poly: c x^m e^{ax} -> c m! x^m/(1-ax)^{m+1}
    F = sp.Integer(0)
    for (a, m), c in A[k].items():
        F += sp.Rational(c.numerator, c.denominator) * factorial(m) * x**m / (1 - a*x)**(m + 1)
    D = sp.prod([(1 - (j + 1)*x)**(2*(k - j) + 1) for j in range(k + 1)])
    N = sp.cancel(sp.together(F * D))
    Np = sp.Poly(N, x)
    # check N polynomial
    assert sp.fraction(sp.together(N))[1].is_number, "not polynomial"
    low = min(m for (m,) in Np.monoms())
    P = sp.Poly(sp.expand(N / x**(k + 1)), x)
    lcD = sp.Poly(D, x).LC()
    print(f"k={k}: deg D={sp.Poly(D,x).degree()} deg N={Np.degree()} lowest x-power in N={low} "
          f"deg P={P.degree()} (target {k*(k+1)}), LC(N)/LC(D)={Np.LC()/lcD}")
    # cross-check series of N/D against Lean T values
NN = 20
T = lean_T(NN, KMAX)
for k in range(KMAX + 1):
    supp = [n for n in range(NN + 1) if T[(n, k)] != 0]
    print(f"k={k}: smallest n with T(n,k)!=0: {min(supp)} ; T(n,k) n=0..10: {[int(T[(n,k)]) if T[(n,k)].denominator==1 else T[(n,k)] for n in range(11)]}")
