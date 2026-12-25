# Theorem A recipe, g=2..: exact closed formulas -> limit solutions of the three regimes -> Newton -> certified discs.
from ball import *
import time
def cis(t): return acb(t.cos(),t.sin())
def polyroots(f,lo,hi,n=4000):
    out=[];h=(hi-lo)/n;v=[f(lo+h*i) for i in range(n+1)]
    for i in range(n):
        if v[i]*v[i+1]<0:
            a,b=lo+h*i,lo+h*(i+1)
            for _ in range(60):
                c=(a+b)/2
                if f(a)*f(c)<=0:b=c
                else:a=c
            out.append((a+b)/2)
    return out
def back(g,eps):
    pi=arb.pi()
    if g==2:
        a=arb(0.5).sqrt(); return [acb(0.5)]*2,[acb(a),acb(-a)],acb(0,a),[0,1.5**.5,-1.5**.5,1j*.5**.5,-1j*.5**.5]
    if g==3:
        a3=arb(1)/5; a=a3.root(3) ; w=[cis(2*pi*k/3) for k in range(3)]
        st=[0]
        for E in (1,-1):
            for r in polyroots(lambda r:E*(r**3-r)-.2,1e-3,2): st+=[r*2.718281828459045**(1j*(math.pi*(E<0)+2*math.pi*k)/3) for k in range(3)]
        return [acb(1)/3]*3,[acb(a)*z for z in w],acb(0),st
    n=g-1; Q=((n-1)+(arb((n-1)**2)-4*n*eps).sqrt())/(2*n); r=(Q+eps).sqrt(); a=r*(1/Q-1).root(n); A=float(a**n)
    st=[]
    for E in (1,-1):
        for s in polyroots(lambda s:E*(s**n-s**(n-2))-A,1e-3,2): st+=[s*complex(math.cos(t),math.sin(t)) for k in range(n) for t in [(math.pi*(E<0)+2*math.pi*k)/n]]
    e=float(eps); d=e**((n-2)/2)
    for k in range(2*n):
        t=math.pi*k/n; s=1-d*math.cos(n*t)/(2*A); st.append(e**.5*s*complex(math.cos(t),math.sin(t)))
    return [acb(1)/n]*n+[acb(eps)],[acb(a)*cis(2*pi*k/n) for k in range(n)]+[acb(0)],r*cis(pi/n),st
if __name__=='__main__':
    ctx.prec=600
    for g in map(int,sys.argv[1:]):
        t=time.time(); eps=arb(1)/(1000 if g<7 else 100); m,p,u0,st=back(g,eps)
        L0=Lens([(m,p)],[[arb(0)]],acb(0))
        U=[L0.newton(acb(complex(s)),200) for s in st]; r0=prove(L0,[u for u in U if u is not None]); U=r0[5]
        R1=sum((-mm/(u0-q)**2 for mm,q in zip(m,p)),acb(0)); f0=abs(L0.ev(u0)[0])
        c=sum((mm/(u0-q)**3 for mm,q in zip(m,p)),acb(0)) # R''/2
        print('g',g,'back',r0[:3],'expect',5*g-5,'|f(u0)|<%.1e |R1|<%.1e |R2/2| %.3g'%(float(f0.upper()),float(abs(R1).upper()),float(abs(c))),'min|det| %.2g'%r0[4],end=' ')
        bb=arb(1)/100 if g<4 else eps**(arb(g-2)/2)/1000; bb=bb.mid(); mu=(bb*bb/10**6).mid(); be=1-bb
        L=Lens([([acb(mu)],[u0]),(m,p)],[[arb(0),be],[arb(0)]*2],acb(0))
        oth=[u for u in U if abs(u-u0)>arb(2)**-100]
        s1=oth; s2=[u0+mu/(((u0-u)/be).conjugate()) for u in oth]; s3=[]
        ga=arb(c.arg())
        for k in range(6):
            th=(arb.pi()*k-ga)/3; rho=(c.conjugate()*bb*bb*cis(-3*th)).real/2; s3.append(u0+mu.sqrt()*(1+mu.sqrt()*rho)*cis(th))
        cnt=[]; al=[]
        for s in (s1,s2,s3):
            X=[L.newton(x,60) for x in s]; X=[x for x in X if x is not None]; cnt.append(len(X)); al+=X
        r=prove(L,al); print('| lens: 1-beta %.1e mu %.1e families'%(float(bb),float(mu)),cnt,'certified',r[:3],'target',10*g-6,'%.1fs'%(time.time()-t),flush=True)
