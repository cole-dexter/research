# size of U^(k) for n=4 in standard reduced coordinates, using python-flint
import sympy as sp, sys, time, flint
sys.path.insert(0,'.')
from reduced import *
def measure(n,masses,kmax,label,tlimit=600):
    S=setup(n,masses)
    vs=list(S['r'].values())+list(S['g'].values())+list(S['d'].values())+list(S['rho'].values())
    msyms=[x for x in S['m'] if isinstance(x,sp.Symbol)]
    allv=vs+msyms; names=[str(v) for v in allv]
    ctx=flint.fmpq_mpoly_ctx.get(names,'degrevlex'); gens=dict(zip(names,ctx.gens()))
    def tofl(e):
        P=sp.Poly(sp.expand(e),*allv); out=ctx.from_dict({tuple(mon):flint.fmpq(int(c.p),int(c.q)) for mon,c in P.terms()}) if P.terms() else ctx.from_dict({})
        return out
    nr=len(S['r']); rl=list(S['r'].values())
    Q=sp.prod([x**3 for x in rl])
    X={str(v): tofl(sp.cancel(S['rhs'][v]*Q)) for v in vs}
    Qf=tofl(Q)
    QG=[tofl(sp.cancel(S['g'][p]*Q/S['r'][p]**2)) for p in S['pairs']]  # g_ij Q / r_ij^2
    N=tofl(sp.expand(S['U']*sp.prod(rl))); e=[1]*nr
    t0=time.time()
    for k in range(1,kmax+1):
        new=ctx.from_dict({})
        for i,nm in enumerate(names[:len(vs)]):
            dN=N.derivative(i)
            if dN!=0: new+=dN*X[nm]
        for i in range(nr):
            if e[i]: new-=e[i]*N*QG[i]
        e=[x+3 for x in e]
        # strip monomial content in r
        mons=new.monoms()
        mn=[min(mm[i] for mm in mons) for i in range(nr)]
        if any(mn):
            new=ctx.from_dict({tuple([mm[i]-mn[i] if i<nr else mm[i] for i in range(len(mm))]):c for mm,c in new.to_dict().items()})
            e=[e[i]-mn[i] for i in range(nr)]
        N=new
        degs=N.degrees(); 
        print('%s n=%d U^(%d): terms=%d  total_deg=%d  deg in r=%s g=%s d=%s rho=%s  denom exps=%s  t=%.1fs'%(label,n,k,len(N),N.total_degree(),max(degs[:nr]),max(degs[nr:2*nr]),max(degs[2*nr:3*nr]),max(degs[3*nr:len(vs)]),e,time.time()-t0)); sys.stdout.flush()
        if time.time()-t0>tlimit: print('  time limit'); break
    return N
if __name__=='__main__':
    measure(3,[1,1,1],6,'equal')
    measure(4,[1,1,1,1],6,'equal',tlimit=400)
    measure(4,None,4,'symbolic masses',tlimit=300)
