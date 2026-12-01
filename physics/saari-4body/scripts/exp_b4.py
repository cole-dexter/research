# Parallelogram (centrally symmetric) 4-body problem, masses (m,m,mu,mu), in Albouy-Chenciner standard coordinates,
# obtained by restricting the general n=4 reduced system. Zero-dimensionality of the planar Saari system (U derivatives 1,2).
import sympy as sp, sys, itertools, subprocess, time
sys.path.insert(0,'.')
from reduced import *
r12,r34,p,q,g12,g34,gp,d12,d34,dp,sg,T=sp.symbols('r12 r34 p q g12 g34 gp d12 d34 dp sg T')
def build(m,mu,nder=2):
    S=setup(4,[m,m,mu,mu]); r,g,d,rho=S['r'],S['g'],S['d'],S['rho']
    gq=(g12+g34)/2-gp; dq=(d12+d34)/2-dp
    sub={r[(0,1)]:r12,r[(2,3)]:r34,r[(0,2)]:p,r[(1,3)]:p,r[(0,3)]:q,r[(1,2)]:q,
         g[(0,1)]:g12,g[(2,3)]:g34,g[(0,2)]:gp,g[(1,3)]:gp,g[(0,3)]:gq,g[(1,2)]:gq,
         d[(0,1)]:d12,d[(2,3)]:d34,d[(0,2)]:dp,d[(1,3)]:dp,d[(0,3)]:dq,d[(1,2)]:dq,
         rho[(0,1)]:sg,rho[(0,2)]:sg,rho[(1,2)]:-sg}
    ders=[]; D=S['U']
    for k in range(nder):
        D=ddt(D,S); ders.append(sp.cancel(D.subs(sub,simultaneous=True)))
        D=sp.cancel(D)
    # consistency: the symmetric locus is invariant (check a few rhs)
    chk=[sp.simplify((S['rhs'][r[(0,2)]]-S['rhs'][r[(1,3)]]).subs(sub,simultaneous=True)),sp.simplify((S['rhs'][g[(0,2)]]-S['rhs'][g[(1,3)]]).subs(sub,simultaneous=True)),
         sp.simplify((S['rhs'][d[(0,2)]]-S['rhs'][d[(1,3)]]).subs(sub,simultaneous=True)),sp.simplify((S['rhs'][rho[(0,1)]]-S['rhs'][rho[(0,2)]]).subs(sub,simultaneous=True)),
         sp.simplify((S['rhs'][rho[(0,1)]]+S['rhs'][rho[(1,2)]]).subs(sub,simultaneous=True))]
    f=lambda e: sp.cancel(e.subs(sub,simultaneous=True))
    Gm=sp.Matrix([[r12**2/4,(q**2-p**2)/4,g12/4,((gq-gp)/2+sg)/2],
                  [(q**2-p**2)/4,r34**2/4,((gq-gp)/2-sg)/2,g34/4],
                  [g12/4,((gq-gp)/2-sg)/2,d12/4,(dq-dp)/4],
                  [((gq-gp)/2+sg)/2,g34/4,(dq-dp)/4,d34/4]])
    return dict(I=f(S['I']),Id=f(S['Id']),K=f(S['K']),U=f(S['U']),L2=f(S['L2']),ders=ders,Gram=Gm,plaw=p**2+q**2-(r12**2+r34**2)/2,chk=chk)
VARS=[r12,r34,p,q,g12,g34,gp,d12,d34,dp,sg]
def minors3(Mx):
    out=[]
    for rows in itertools.combinations(range(4),3):
        for cols in itertools.combinations(range(4),3):
            if rows<=cols: out.append(sp.expand(Mx.extract(rows,cols).det()))
    return out
def polys_for(m,mu,u,w2,planar=True,nder=2):
    B=build(m,mu,nder)
    eqs=[B['I']-1,B['Id'],B['U']-u,B['K']-sp.Rational(1,2)*u,B['L2']-w2,B['plaw']]+B['ders']+(minors3(B['Gram']) if planar else [])
    P=[sp.Poly(sp.expand(sp.fraction(sp.cancel(sp.together(e)))[0]),*VARS).clear_denoms()[1].as_expr() for e in eqs]
    return [x for x in P if x!=0],B
def singular(P,char=32003,timeout=1000,params=None):
    names=[str(v) for v in VARS]+['T']
    ring='ring R=%s,(%s),dp;'%(char if not params else '(%d,%s)'%(char,params),','.join(names))
    code=ring+'\noption(redSB);\nideal I=\n%s,\nT*r12*r34*p*q-1;\nideal G=std(I);\nprint("dim="+string(dim(G))+" vdim="+string(vdim(G)));\nquit;\n'%(',\n'.join(str(x).replace('**','^') for x in P))
    open('b4.sing','w').write(code); t=time.time()
    try: out=subprocess.run(['Singular','-q','b4.sing'],capture_output=True,text=True,timeout=timeout).stdout.strip()
    except subprocess.TimeoutExpired: out='TIMEOUT'
    return out,time.time()-t
if __name__=='__main__':
    R=sp.Rational
    for (m,mu,u,w2v) in [(1,1,R(7,2),R(5,3)),(1,2,R(9,2),R(5,7)),(3,5,R(31,2),R(11,3))]:
        P,B=polys_for(m,mu,u,w2v)
        if m==1 and mu==1: print('invariance checks (should be zeros):',B['chk'])
        info=[(len(sp.Poly(x,*VARS).terms()),sp.Poly(x,*VARS).total_degree()) for x in P]
        out,t=singular(P)
        print('parallelogram m=%s mu=%s u=%s w^2=%s: #eqs=%d (terms,deg) of first 8: %s -> %s (%.1fs)'%(m,mu,u,w2v,len(P),info[:8],out,t)); sys.stdout.flush()
