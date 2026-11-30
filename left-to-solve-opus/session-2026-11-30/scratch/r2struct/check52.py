# For (5,2): with x=2p-1 forced, need integers q with (2p-1)(q^2-q+1)=K and G q^2=(2p-1)Cp(q-1)+2.
# Show incompatibility: from second, q in (U-2,U) with U=(2p-1)Cp/G ; from first q ~ sqrt(K/(2p-1)).
from math import isqrt
from sympy import primerange
from fractions import Fraction
def Cp(p): return p**5-p**4+p**2-p+1
def G(p): return p**4+2*p**3-3*p**2+3*p-1
def K(p): return 5*p**5-2*p**3+2*p+2
firstbad=None
for p in range(5,2000):
    U=Fraction((2*p-1)*Cp(p),G(p))
    # upper bound for q from first eq: q^2-q+1 = K/(2p-1) -> q < sqrt(K/(2p-1))+1
    qmax_first=isqrt(K(p)//(2*p-1))+2
    if U-2 <= qmax_first:
        firstbad=p
print("largest p where inequality argument fails:",firstbad)
# direct check for small primes p=5 mod 6 up to 200: does any integer q satisfy both equations?
for p in [pp for pp in primerange(5,200) if pp%6==5]:
    sols=[]
    Kp=K(p)
    if Kp%(2*p-1)==0:
        t=Kp//(2*p-1)  # q^2-q+1=t
        disc=4*t-3; r=isqrt(disc)
        if r*r==disc and (1+r)%2==0:
            qq=(1+r)//2; sols.append(qq)
    print(p, "x=2p-1 first-eq solutions:",sols)
