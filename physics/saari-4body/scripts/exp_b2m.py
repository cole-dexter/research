import sympy as sp, subprocess, time, sys
from exp_b2 import *
def msolve(polys,vars_,char=65521,timeout=100,sat=True):
    names=[str(v) for v in vars_]+(['T'] if sat else [])
    P=[str(sp.Poly(x,*vars_).clear_denoms()[1].as_expr()).replace('**','^') for x in polys]
    if sat: P.append('T*a*b*p*q-1')
    open('b2.ms','w').write(','.join(names)+'\n%d\n'%char+',\n'.join(P)+'\n')
    t=time.time()
    try: subprocess.run(['msolve','-f','b2.ms','-o','b2.out','-t','1','-v','0'],capture_output=True,text=True,timeout=timeout)
    except subprocess.TimeoutExpired: return 'TIMEOUT',time.time()-t
    out=open('b2.out').read()
    return out,time.time()-t
R=sp.Rational
for (m,mu,u,w2v) in [(1,1,R(7,2),R(5,3)),(1,2,R(9,2),R(5,7))]:
    polys,vars_,S,ders=system(m,mu,u,w2v)
    info=[(len(sp.Poly(x,*vars_).terms()),sp.Poly(x,*vars_).total_degree()) for x in polys]
    out,t=msolve(polys,vars_)
    import re
    head=out[:200].replace('\n',' ')
    mm=re.match(r'\[(-?\d+),\s*\[?(\d+)?,?\s*(\d+)?,\s*(\d+)?',out.replace('\n',''))
    print('parallelogram m=%s mu=%s u=%s w^2=%s: (terms,deg) per eq %s\n   msolve (char 65521) output head: %s ... (%.1fs)'%(m,mu,u,w2v,info,head,t)); sys.stdout.flush()
