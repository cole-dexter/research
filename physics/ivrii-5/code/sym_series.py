"""Symbolic-shape series: sizes and timings of the order-n equations (shape p_j,q_j as ring variables)."""
import sys, time, pickle
from jets import Jets
k=int(sys.argv[1]); N=int(sys.argv[2])
J=Jets(k,N,symbolic=True)
t=time.time(); eq=J.equations(verbose=True); tt=time.time()-t
print('k',k,'N',N,'series time %.1fs'%tt)
for n in sorted(eq):
    print(' order',n,'neqs',len(eq[n]),'terms',[len(x) for x in eq[n]],'maxdeg',max(x.total_degree() for x in eq[n]))
if 0:
    f.write(','.join(J.names[2:])+'\n')
    for c in J.closure_eqs(): f.write('C;'+str(c)+'\n')
    for n in sorted(eq):
        for x in eq[n]: f.write('%d;%s\n'%(n,x))
