"""Numeric-shape prolongation tower: for one rational k-gon, the ideal I_N of mirror jets with j^N(T)=id."""
import sys, time
from flint import fmpq
from jets import Jets, rational_polygon
from sing import run_singular, ideal_script
k=int(sys.argv[1]); N=int(sys.argv[2]); which=int(sys.argv[3]) if len(sys.argv)>3 else 0
F=fmpq
shapes={3:[([0,F(3,2),-2],[1]), ([0,F(2,3),-F(5,2)],[1])],
        4:[([0,F(3,4),F(5,2),-F(7,5)],[1,F(6,5)]), ([0,F(1,2),F(7,3),-F(9,5)],[1,F(2,3)])],
        5:[([0,F(1,3),F(6,5),F(7,2),-F(5,4)],[1,F(6,5),F(4,5)]), ([0,F(2,5),F(3,2),F(9,2),-F(4,3)],[1,F(1,2),F(3,5)])]}
p,q=rational_polygon(k,*shapes[k][which])
print('k',k,'N',N,'p',p,'q',q, flush=True)
J=Jets(k,N,p,q)
print('closure check', [str(c) for c in J.closure_eqs()])
t=time.time(); eq=J.equations(); print('series time %.1fs'%(time.time()-t), flush=True)
polys=[]
for n in range(1,N+1):
    new=[x for x in eq.get(n,[]) if not x.is_zero()]
    polys += new
    names=sorted([x for x in J.jetnames if int(x[2:])<=n+1],key=lambda x:(-int(x[2:]),int(x[1])))
    body='ideal G=std(I); print("dim "+string(dim(G))+" mult "+string(mult(G))+" size "+string(size(G)));\n'
    CH=sys.argv[4] if len(sys.argv)>4 else '0'
    try:
        out,tt=run_singular(ideal_script(names,polys,body,order='('+','.join(['dp(%d)'%k]*n)+')',char=CH),timeout=1500)
    except Exception as e:
        out,tt='TIMEOUT '+str(e)[:80],1500
    print('--- order N=%d: +%d eqs (terms %s), %d jet variables, Singular %.1fs'%(n,len(new),[len(x) for x in new],len(names),tt))
    print(out.strip()[:2500], flush=True)
