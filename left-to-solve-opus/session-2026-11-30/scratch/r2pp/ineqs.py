import sympy as sp, pickle
exec(open('/tmp/claude-0/wf/scratch/r2pp/pat.py').read().split("if __name__")[0])
out={}
for (a,b) in [(3,3),(5,5),(5,3)]:
    S=setup(a,b); out[(a,b)]=S
pickle.dump(out,open('pats.pkl','wb'))
def P2f(e):
    P=sp.Poly(e,p,q); ms=P.monoms(); cs=[int(c) for c in P.coeffs()]
    return lambda x,y: sum(c*x**i*y**j for (i,j),c in zip(ms,cs))
# (3,3)
S=out[(3,3)]
A=p**3 + p**2*q - p**2 + p*q**2 - p*q + p + q**3 - q**2 + q
B=p**5 - 2*p**4*q - p**4 - p**3*q**3 + 2*p**3*q**2 + 2*p**3*q - p**3 + 2*p**2*q**3 - 2*p**2*q**2 - p**2*q + 2*p**2 - 2*p*q**4 + 2*p*q**3 - p*q**2 - p*q + p + q**5 - q**4 - q**3 + 2*q**2 + q - 2
fA,fB,fd=P2f(A),P2f(B),P2f(S['d'])
bad=[]
for x in range(5,400):
    y=x+1
    while y**3<2*x**4:
        Av=fA(x,y);Bv=fB(x,y);dv=fd(x,y)
        if not (Bv<0 and 4*Av*(-Bv)<3*dv*dv): bad.append((x,y))
        y+=1
print('(3,3) failures of 0<J<3 :',len(bad), bad[:10], 'max p',max([b[0] for b in bad]) if bad else None)
# (5,5)
S=out[(5,5)]
C55=p**8 - p**7 - p**6 + p**5 + p**3*q**2 - 2*p**3 + p**2*q**3 - p**2*q**2 - p**2*q + p**2 - p*q**2 + 2*p + q**8 - q**7 - q**6 + q**5 - 2*q**3 + q**2 + 2*q - 1
fC,fd=P2f(C55),P2f(S['d'])
bad=[]
for x in range(5,400):
    y=x+1
    while 5*y**5-2*y**3<2*x**6:
        Cv=fC(x,y);dv=fd(x,y)
        if not (0<Cv<dv): bad.append((x,y))
        y+=1
print('(5,5) failures of 0<C<d :',len(bad), bad[:10])
# (5,3)
S=out[(5,3)]
C53=p**8 - p**7 - p**6 + p**5 - p**3*q - p**2*q**2 + p**2*q - p**2 + p*q - q**5 + q**4 - q**3 + 2*q**2 - q + 1
fC,fd,fNk=P2f(C53),P2f(S['d']),P2f(S['Nk'])
bad=[]
for x in range(5,300):
    y=x+1
    while y**3<2*x**6:
        if 2*y**3>5*x**4:
            Cv=fC(x,y);dv=fd(x,y)
            okH = (-dv<Cv<dv/2) if y<=x*x else False
            # 2p-k in (1,7): k = Nk/d ; 2p-k = (2p d - Nk)/d
            okm = False
            if 3*y>=x*x:
                num=2*x*dv-fNk(x,y)
                okm = (dv<num<7*dv)
            if not (okH or okm): bad.append((x,y))
        y+=1
print('(5,3) failures :',len(bad), bad[:10], bad[-5:])
