"""Symbolic prolongation by Groebner bases.  ideal(closure, orders<=n) in K[jets (top order first), shape].
usage: sym_elim.py k n char timeout mode [name=value ...]   (name=value fixes shape variables numerically)
mode: dim | elim (elimination ideal in the shape variables + minimal primes)"""
import sys, time, re
from flint import fmpq
from jets import Jets
from sing import run_singular, ideal_script
k=int(sys.argv[1]); n=int(sys.argv[2]); char=sys.argv[3]; to=int(sys.argv[4]); mode=sys.argv[5]
fix={}
for a in sys.argv[6:]:
    kk,vv=a.split('='); fix[kk]=fmpq(*map(int,vv.split('/'))) if '/' in vv else fmpq(int(vv))
J=Jets(k,n,symbolic=True)
t=time.time(); eq=J.equations(); print('series %.1fs'%(time.time()-t),flush=True)
polys=list(J.closure_eqs())
for d in range(1,n+1): polys+=[x for x in eq[d] if not x.is_zero()]
if fix:
    polys=[x.subs({kk:vv for kk,vv in fix.items()}) for x in polys]
    polys=[x for x in polys if not x.is_zero()]
jn=sorted(J.jetnames,key=lambda x:(-int(x[2:]),int(x[1])))
shape=[x for x in J.shapenames if x not in fix]
body='''int t0=rtimer; ideal G=std(I); print("std: dim "+string(dim(G))+" size "+string(size(G))+" time "+string(rtimer-t0)+"s");
'''
if mode=='elim':
    body+='''ideal E=eliminate(G,%s); E=std(E); print("shape elimination ideal: size "+string(size(E))+" dim "+string(dim(E))+" time "+string(rtimer-t0)+"s");
LIB "primdec.lib"; list L=minAssGTZ(E); int i;
for(i=1;i<=size(L);i++){print("E-component "+string(i)+" dim "+string(dim(std(L[i])))+" gens "+string(size(L[i]))); if(size(string(L[i]))<1200){print(L[i]);} }
'''%('*'.join(jn))
order='('+','.join(['dp(%d)'%k]*n)+',dp(%d))'%len(shape)
try:
    out,tt=run_singular(ideal_script(jn+shape,polys,body,order=order,char=char),timeout=to)
except Exception as e:
    out,tt='TIMEOUT',to
print('k',k,'n',n,'char',char,'fixed',{a:str(b) for a,b in fix.items()},'gens',len(polys),'terms',sum(len(x) for x in polys),'Singular %.1fs'%tt); print(out[-3500:])
