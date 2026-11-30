import sympy as sp
p,q=sp.symbols('p q')
cP=p**3-p**2+1; cR=q**3-q**2+1
d=sp.expand(p**3*q**3-cP*cR)
g=sp.expand(p**4*q - p**3*q + p*q**4 - p*q**3 + p*q - p - q + 1)   # L*d = 2g
g5=sp.expand(p**5 - p**4 + p**3 - p**2*q - p*q**2 + p*q - p + q**5 - q**4 + q**3 - q + 1)
# check g5 in ideal: g5 = x*d + y*Nk ... find quotient value g5/d at numeric
num=sp.expand(4*g5*d-4*g**2-4*g*d+4*d**2)
print(sp.Poly(num,p,q).total_degree())
print(sp.factor(num))
