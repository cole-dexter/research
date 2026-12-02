"""Period 3 with fully symbolic triangle (p1..p3,q1..q3 + closure): prolongation to order N."""
import sys, time
from jets import Jets
from sing import run_singular, ideal_script
N=int(sys.argv[1]) if len(sys.argv)>1 else 2
J=Jets(3,N,symbolic=True)
t=time.time(); eq=J.equations(verbose=True); print('series time %.1fs'%(time.time()-t), flush=True)
clo=J.closure_eqs()
print('closure eqs:'); [print('  ',c) for c in clo]
polys=list(clo)
for n in range(1,N+1):
    new=[x for x in eq[n] if not x.is_zero()]; polys+=new
    print('order',n,'new eqs',len(new),'terms',[len(x) for x in new],'degrees',[x.total_degree() for x in new])
    jn=[x for x in J.jetnames if int(x[2:])<=n+1]
    body='''ideal G=std(I); print("dim "+string(dim(G))+" size "+string(size(G)));
if(size(G)<=12){print(G);}
LIB "primdec.lib";
list L=minAssGTZ(G); int i;
for(i=1;i<=size(L);i++){print("component "+string(i)+" dim "+string(dim(std(L[i])))); print(L[i]);}
'''
    out,tt=run_singular(ideal_script(jn+J.shapenames,polys,body,order='(dp(%d),dp(6))'%len(jn)))
    print('--- order N=%d: %d generators, Singular %.2fs'%(n,len(polys),tt)); print(out.strip()[:5000], flush=True)
