from ball import *
import random,time,cmath
C='../lenses/'
W=.6; AXIS=False
def starts(L,n,rng):
    c=[complex(p) for m,pp in L.pl for p in pp]
    out=[]
    for _ in range(n):
        p=rng.choice(c); out.append(p+10**rng.uniform(-3,W)*cmath.exp(2j*math.pi*rng.random()))
    return out
def aimed(L,n,rng):
    # starts whose ray passes close to a mass of a later plane
    out=[]
    for _ in range(n):
        k=rng.randrange(1,L.K); p=rng.choice(L.pl[k][1]); T=p+acb(10**rng.uniform(-2.5,.3)*cmath.exp(2j*math.pi*rng.random()))
        M=Lens(L.pl[:k],[r[:k] for r in L.beta[:k]],T); M.w=[L.beta[j][k] for j in range(k)]
        z=starts(L,1,rng)[0]; x=M.newton(acb(z.real,z.imag),30)
        if x is not None: out.append(x)
    return out
def multistart(L,n,seed,known=(),T=90):
    rng=random.Random(seed); P=list(known); t=time.time()
    st=[acb(s.real,s.imag) for s in starts(L,n,rng)]
    if L.K>1: st=aimed(L,n//4,rng)+st
    for s in st:
        if time.time()-t>T: break
        x=L.newton(s,40)
        if x is not None and all(abs(x-z)>arb(2)**(-60) for z in P): P.append(x)
    return P
def tail(L):
    """drop the (very light) front mass"""
    K=L.K; return Lens(L.pl[1:],[[L.beta[j][k] for k in range(1,K)] for j in range(1,K)],L.y)
def conjs(L,U):
    # extra starts: mirror images (useful for nearly symmetric lenses)
    U=list(U)
    ax=[acb(-10+.001*i) for i in range(20000)] if AXIS else []
    for u in ax+[z.conjugate() for z in U]:
        x=L.newton(u,30)
        if x is not None and all(abs(x-z)>arb(2)**(-60) for z in U): U.append(x)
    return U
def light(L,n,seed,T=90):
    U=multistart(tail(L),n,seed,T=T); U=multistart(tail(L),0,seed,known=U,T=T) ; U=conjs(tail(L),U); mu=L.pl[0][0][0]; b=L.beta[0][1]; out=[]
    st=list(U)+[mu/((-u/b).conjugate()) for u in U if abs(u)>arb(2)**(-60)]
    sm=mu.real.sqrt()
    st+=[sm*acb(math.cos(2*math.pi*k/360),math.sin(2*math.pi*k/360)) for k in range(360)]
    for s in st:
        x=L.newton(s,80)
        if x is not None: out.append(x)
    return len(U),out
if __name__=='__main__':
    ctx.prec=200
    which=sys.argv[1]; fn,mode,n=which.split(':'); n=int(n)
    if mode=='L': ctx.prec=700; AXIS=len(sys.argv)>3; W=float(sys.argv[2]) if len(sys.argv)>2 else W
    L=load(C+fn+'.json'); t=time.time()
    if mode=='M': r=prove(L,multistart(L,n,1))
    else:
        nt,p=light(L,n,1); r=prove(L,p); print('tail images found',nt,end=' ')
    print(fn,'certified',r[0],'+',r[1],'-',r[2],'distinct limits',r[3],'min|det| %.3g'%r[4],'%.0fs'%(time.time()-t),flush=True)
