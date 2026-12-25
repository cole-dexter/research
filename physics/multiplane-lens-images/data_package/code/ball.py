# Independent ball-arithmetic test for multi-plane point lenses (python-flint). Own code.
# Lens: planes = [(masses, positions), ...]; beta[j][k]; source y.  f(x)=x-sum a_j-y.
# Disc test: Y = f'(c)^{-1} (approx). If |Y f(c)| + r*sup_D ||Y f'(X)-I|| < r and sup<1 on disc D(c,r), then f has exactly one
# zero in D(c,r) and f' is invertible on the whole of D: the image is nondegenerate.
import sys; pass
from flint import acb, arb, fmpq, ctx
import json, math
from fractions import Fraction as Fr
def q(s): f=Fr(s); return arb(fmpq(f.numerator,f.denominator))
class Lens:
    def __init__(s,pl,beta,y): s.pl,s.beta,s.y=pl,beta,y; s.K=len(pl); s.w=[arb(1)]*len(pl)
    def ev(s,x):
        X=[];A=[];B=[];a=[];aA=[];aB=[]
        for k in range(s.K):
            xk,Ak,Bk=x,acb(1),acb(0)
            for j in range(k):
                b=s.beta[j][k]; xk=xk-b*a[j]; Ak=Ak-b*aA[j]; Bk=Bk-b*aB[j]
            R=acb(0);D=acb(0)
            for m,p in zip(*s.pl[k]):
                h=1/(xk-p); R+=m*h; D-=m*h*h
            a.append(R.conjugate()); aA.append((D*Bk).conjugate()); aB.append((D*Ak).conjugate())
        f=x-s.y;F=acb(1);G=acb(0)
        for j in range(s.K): f-=s.w[j]*a[j];F-=s.w[j]*aA[j];G-=s.w[j]*aB[j]
        return f,F,G
    def newton(s,x,it=60,big=50):
        x=x.mid(); tol=arb(2)**(-(ctx.prec*3//4))
        for _ in range(it):
            f,F,G=s.ev(x); f,F,G=f.mid(),F.mid(),G.mid()
            d=(F*F.conjugate()-G*G.conjugate()).real
            if not f.is_finite() or not d.is_finite() or d==0: return None
            h=((F.conjugate()*f-G*f.conjugate())/d).mid(); x=(x-h).mid()
            if not x.is_finite() or abs(x)>big: return None
            if abs(h)<tol*(abs(x)+tol): return x
        return None
    def certify(s,c,r):
        f,F,G=s.ev(c); F0,G0=F.mid(),G.mid(); d=(F0*F0.conjugate()-G0*G0.conjugate()).real.mid()
        Yf=abs((F0.conjugate()*f-G0*f.conjugate())/d)
        D=acb(arb(c.real,r),arb(c.imag,r)); _,F,G=s.ev(D)
        if not (F.is_finite() and G.is_finite()): return None
        P=(F0.conjugate()*F-G0*G.conjugate())/d-1; Q=(F0.conjugate()*G-G0*F.conjugate())/d
        n=abs(P)+abs(Q)
        if n<1 and Yf+r*n<r:
            # f' is invertible on all of D, so the sign of det is constant there: read it at the centre
            _,F,G=s.ev(c); dd=(F*F.conjugate()-G*G.conjugate()).real
            return 1 if dd>0 else -1 if dd<0 else None
        return None
def prove(L,pts):
    """distinct limits -> disjoint certified discs. returns (n,+,-,min |det|)"""
    P=[]
    for x in pts:
        if all(abs(x-z)>arb(2)**(-(ctx.prec//2))*(1+0*abs(x)) for z in P): P.append(x)
    ok=[];rad=[]
    for i,x in enumerate(P):
        d=min([abs(x-z).mid() for j,z in enumerate(P) if j!=i],key=float) if len(P)>1 else arb(1)
        for e in range(2,ctx.prec//3):
            r=(d*arb(2)**(-e)).mid(); s=L.certify(x,r)
            if s is not None: ok.append((x,s));rad.append(r);break
    for i in range(len(ok)):
        for j in range(i): assert abs(ok[i][0]-ok[j][0])>rad[i]+rad[j]
    dets=[]
    for x,_ in ok:
        _,F,G=L.ev(x); dets.append(abs(float((F*F.conjugate()-G*G.conjugate()).real)))
    return len(ok),sum(s==1 for _,s in ok),sum(s==-1 for _,s in ok),len(P),min(dets),[x for x,_ in ok]
def betas(t): return [[(t[k]-t[j])/(t[k]*(1-t[j])) if k>j else arb(0) for k in range(len(t))] for j in range(len(t))]
def load(fn,shift=True):
    d=json.load(open(fn)); pl=[]
    P=[[acb(q(a),q(b)) for a,b in pp] for pp in d['p']]; o=P[0][0] if shift else acb(0)
    for m,pp in zip(d['m'],P): pl.append(([acb(q(v)) for v in m],[p-o for p in pp]))
    b=betas([q(v) for v in d['t']]) if 't' in d else [[arb(0),q(d['beta'])],[arb(0)]*2]
    return Lens(pl,b,acb(q(d['y'][0]),q(d['y'][1]))-o)
