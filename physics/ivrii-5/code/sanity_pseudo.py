"""Sanity check of the system on a KNOWN 4-reflective pseudo-billiard (Glutsyuk type 1: mirror a=c is a line,
b and d symmetric in it; skew law at the two vertices on the line).  In our chart: q1=q3=-1.
The tower must NOT become empty there, and must have one new free jet per order (b arbitrary)."""
import itertools, sys
from flint import fmpq as F
from jets import Jets
from sing import run_singular, ideal_script
N=int(sys.argv[1]) if len(sys.argv)>1 else 4
found=[]
for s in itertools.product([1,-1],repeat=4):
    for r in (F(4,3),F(3,4)):
        for a,c in ((F(4,3),F(3,4)),(F(3,4),F(4,3))):
            p=[s[0]*a,s[1]*1,s[2]*c,s[3]*1]; q=[F(-1),r,F(-1),1/r]
            J=Jets(4,1,p,q)
            if all(x.is_zero() for x in J.closure_eqs()): found.append((p,q))
print('closed pseudo-kites found:',len(found))
for p,q in found[:2]:
    J=Jets(4,N,p,q); eq=J.equations(); polys=[]
    print('p',p,'q',q)
    for n in range(1,N+1):
        polys+=[x for x in eq.get(n,[]) if not x.is_zero()]
        names=sorted([x for x in J.jetnames if int(x[2:])<=n+1],key=lambda x:(-int(x[2:]),int(x[1])))
        out,tt=run_singular(ideal_script(names,polys,'ideal G=std(I); print("dim "+string(dim(G))+" mult "+string(mult(G)));\n',order='('+','.join(['dp(4)']*n)+')'),timeout=300)
        print('   order %d: %s (Singular %.1fs)'%(n,out.strip().replace('\n',' '),tt),flush=True)
