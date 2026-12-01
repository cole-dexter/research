# Centrally symmetric (parallelogram) planar 4-body problem: bodies at +-z1 (mass m), +-z2 (mass mu).
# Invariant submanifold of the planar 4-body problem with masses (m,m,mu,mu). Saari system and zero-dimensionality.
import sympy as sp, subprocess, time, sys
z1,z1b,z2,z2b,w1,w1b,w2,w2b,a,b,p,q,T=sp.symbols('z1 z1b z2 z2b w1 w1b w2 w2b a b p q T')
def build(m,mu):
    acc1=lambda Z1,Z2: -m*Z1/(4*a**3)-mu*(Z1-Z2)/p**3-mu*(Z1+Z2)/q**3
    acc2=lambda Z1,Z2: -mu*Z2/(4*b**3)+m*(Z1-Z2)/p**3-m*(Z1+Z2)/q**3
    rhs={z1:w1,z1b:w1b,z2:w2,z2b:w2b,w1:acc1(z1,z2),w1b:acc1(z1b,z2b),w2:acc2(z1,z2),w2b:acc2(z1b,z2b),
         a:(z1*w1b+z1b*w1)/(2*a), b:(z2*w2b+z2b*w2)/(2*b),
         p:((z1-z2)*(w1b-w2b)+(z1b-z2b)*(w1-w2))/(2*p), q:((z1+z2)*(w1b+w2b)+(z1b+z2b)*(w1+w2))/(2*q)}
    ddt=lambda e: sum(sp.diff(e,v)*f for v,f in rhs.items())
    I=2*m*a**2+2*mu*b**2; Id=2*m*(z1*w1b+z1b*w1)+2*mu*(z2*w2b+z2b*w2)
    K=m*w1*w1b+mu*w2*w2b; U=m**2/(2*a)+mu**2/(2*b)+2*m*mu*(1/p+1/q)
    Lam=m*(z1b*w1-z1*w1b)+mu*(z2b*w2-z2*w2b)   # = 2i * (ang. mom.)/2 ; total L = Lam/i
    return dict(rhs=rhs,ddt=ddt,I=I,Id=Id,K=K,U=U,Lam=Lam)
def system(m,mu,u,w2val,nder=2):
    S=build(m,mu); ddt=S['ddt']
    eqs=[S['I']-1,S['Id'],S['U']-u,S['K']-sp.Rational(1,2)*u,S['Lam']**2+w2val,
         b**2-z2*z2b,p**2-(z1-z2)*(z1b-z2b),q**2-(z1+z2)*(z1b+z2b)]
    D=S['U']; ders=[]
    for k in range(nder):
        D=sp.cancel(ddt(D)); ders.append(D); eqs.append(D)
    gauge={z1:a,z1b:a}
    vars_=[a,b,p,q,z2,z2b,w1,w1b,w2,w2b]
    polys=[]
    for e in eqs:
        e=sp.fraction(sp.cancel(sp.together(e.subs(gauge))))[0]
        polys.append(sp.expand(e))
    return polys,vars_,S,ders
def singular(polys,vars_,char,params='',extra='',timeout=900):
    names=[str(v) for v in vars_]+['T']
    P=[sp.Poly(x,*vars_) for x in polys]
    ring='ring R=(%s%s),(%s),dp;'%(char,(','+params) if params else '',','.join(names))
    code=ring+'\noption(redSB);\nideal I=\n%s,\nT*a*b*p*q-1;\nideal G=std(I);\nprint("dim="+string(dim(G))+" vdim="+string(vdim(G)));\n%squit;\n'%(',\n'.join(str(x.as_expr()).replace('**','^') for x in P),extra)
    open('b2.sing','w').write(code); t=time.time()
    try: out=subprocess.run(['Singular','-q','b2.sing'],capture_output=True,text=True,timeout=timeout).stdout.strip()
    except subprocess.TimeoutExpired: out='TIMEOUT'
    return out,time.time()-t
if __name__=='__main__':
    R=sp.Rational
    for (m,mu,u,w2v) in [(1,1,R(7,2),R(5,3)),(1,2,R(9,2),R(5,7)),(3,5,R(31,2),R(11,3))]:
        polys,vars_,S,ders=system(m,mu,u,w2v)
        polys=[sp.Poly(x,*vars_).clear_denoms()[1].as_expr() for x in polys]
        info=[(len(sp.Poly(x,*vars_).terms()),sp.Poly(x,*vars_).total_degree()) for x in polys]
        out,t=singular(polys,vars_,32003)
        print('parallelogram m=%s mu=%s u=%s w^2=%s: (terms,deg) per eq %s -> %s (%.1fs)'%(m,mu,u,w2v,info,out,t)); sys.stdout.flush()
