# numerical test of the composition argument: planes of B put at tau -> lambda*tau (tau=1/t-1), B shrunk around the source of A
import sys; pass
exec(open('certs.py').read().split("if __name__")[0])
ctx.prec=500; C='../lenses/lens111_18a.json'
d=json.load(open(C)); t=[q(v) for v in d['t']]; A=load(C)
IA=prove(A,multistart(A,20000,3,T=40))[5]; print('A images',len(IA),flush=True)
def comp(A,tA,IA,B,tB,IB,de,la):
    T=[1/x-1 for x in tA]+[la*(1/x-1) for x in tB]; n=len(T)
    be=[[1-T[k]/T[j] if k>j else arb(0) for k in range(n)] for j in range(n)]
    pl=A.pl+[([m*de*de for m in ms],[A.y+de*(p-B.y) for p in ps]) for ms,ps in B.pl]
    L=Lens(pl,be,A.y); out=[]
    for w in IB:
        A2=Lens(A.pl,A.beta,A.y+de*(w-B.y))
        for x in IA:
            z=A2.newton(x); z=None if z is None else L.newton(z)
            if z is not None: out.append(z)
    return prove(L,out)[:5]
E11=Lens([([acb(1)],[acb(0)]),([acb(1)],[acb(0.3)])],betas([arb(.4),arb(.7)]),acb(0.1))
print('(1,1,1)|(1,1,1):',comp(A,t,IA,A,t,IA,arb(10)**-5,arb(10)**-16),flush=True)
