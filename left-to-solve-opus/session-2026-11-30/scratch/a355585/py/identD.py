import sympy as sp
c,s,r,m,j=sp.symbols('c s r m j')
E=r-2*s+j*c; D=r+2*s+j*c
dr=c*s/r; ds=c; dc=-s
def d(e):
    return sp.diff(e,c)*dc+sp.diff(e,s)*ds+sp.diff(e,r)*dr
A=3*c+j*r
gens=[j,r,s,c,m]
G=sp.groebner([j**2+1, s**2+c**2-1, r**2-4+c**2], *gens, order='lex')
def red(e):
    num=sp.numer(sp.together(e))
    return G.reduce(sp.expand(num))[1]
lhs=r*(d(A)*E*D + A*(m*d(E)*D-(m+1)*E*d(D)))
rhs=(m+1)*E**2-7*(2*m+1)*E*D+m*D**2
print("identity D remainder:", red(lhs-rhs))
lam=c/(2-c**2+s*r)
print("W = lam(c+is):", red(E/D-lam*(c+j*s)))
print("1-W = 4s/D:", red(1-E/D-4*s/D))
print("f0:", red((r+2*s)/(((r+2*s)**2+c**2)*r)-(1-s/r)/4))
print("|D|^2:", red((r+2*s)**2+c**2-4*(2-c**2+s*r)))
