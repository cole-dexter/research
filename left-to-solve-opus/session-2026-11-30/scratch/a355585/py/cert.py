import mpmath as mp
mp.mp.dps=50
def lam(y):
    c=mp.cos(y); s=mp.sin(y); r=mp.sqrt(4-c*c)
    return c/(2-c*c+s*r)
def G(n,y):
    if n<0: return mp.mpf(0)
    c=mp.cos(y); s=mp.sin(y); r=mp.sqrt(4-c*c)
    return (1-lam(y)**n*mp.cos(n*y))/(s*r)
def Gexact(n,y):  # literal Lean integrand
    c=mp.cos(y); x=mp.acosh(2/c-c)
    return (1-mp.exp(-n*x)*mp.cos(n*y))/(mp.sinh(x)*c)
def Psi(n,y):
    W=lam(y)*mp.expj(y); p=mp.expj(2*y)
    return 2*mp.im((W-p**2)*(W+1)*W**(n-2)/(p*(W-1)))
for n in [2,3,4,7,12]:
    for y in [mp.mpf('0.1'),mp.mpf('0.7'),mp.mpf('1.3')]:
        lhs=(n-1)*G(n,y)-(15*n-22)*G(n-1,y)+(15*n-23)*G(n-2,y)-(n-2)*G(n-3,y)
        rhs=mp.diff(lambda t: Psi(n,t), y)
        print(n, mp.nstr(y,3), mp.nstr(lhs-rhs,5), mp.nstr(G(n,y)-Gexact(n,y),5))
for n in [2,3,5]:
    print("Psi near 0:", n, mp.nstr(Psi(n,mp.mpf('1e-20')),15), " near pi/2:", mp.nstr(Psi(n,mp.pi/2-mp.mpf('1e-20')),15))
print("complex identity test")
def K(y):
    c=mp.cos(y); s=mp.sin(y); r=mp.sqrt(4-c*c)
    W=lam(y)*mp.expj(y)
    N=c*s*(7-4*c*c)-c*r*(4*c*c-3)-1j*(2-c*c+s*r)*(4*c*c-1)
    return (W+1)*N/(1j*c-2*s-r)
def Qc(y):
    W=lam(y)*mp.expj(y); p=mp.expj(2*y)
    return (W-p**2)*(W+1)/(p*(W-1))
for y in [mp.mpf('0.2'),mp.mpf('1.1')]:
    print("K vs exp(iy)Q:", mp.nstr(K(y)-mp.expj(y)*Qc(y),5))
for n in [2,3,6]:
    for y in [mp.mpf('0.3'),mp.mpf('1.2')]:
        c=mp.cos(y); s=mp.sin(y); r=mp.sqrt(4-c*c)
        W=lam(y)*mp.expj(y)
        g=lambda m: (1-W**m)/(s*r) if m>=0 else 0
        lhs=(n-1)*g(n)-(15*n-22)*g(n-1)+(15*n-23)*g(n-2)-(n-2)*g(n-3)
        f=lambda t: -2j*Qc(t)*(lam(t)*mp.expj(t))**(n-2)
        rhs=mp.diff(f,y)
        print(n, mp.nstr(y,3), mp.nstr(lhs-rhs,5))
