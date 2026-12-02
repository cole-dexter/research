"""Period 4: numeric towers at special real admissible quadrilaterals (all q_j>0): generic, kite, rhombus, square,
and at pseudo-billiard (some q_j<0) shapes.  Reports dim/multiplicity of the jet ideal at each order."""
import sys, time
from flint import fmpq as F
from jets import Jets, rational_polygon
from sing import run_singular, ideal_script
N=int(sys.argv[1]); sel=sys.argv[2:] 
shapes={
 'generic': rational_polygon(4,[0,F(3,4),F(5,2),-F(7,5)],[1,F(6,5)]),
 'generic2': rational_polygon(4,[0,F(1,2),F(7,3),-F(9,5)],[1,F(2,3)]),
 'kite': ([F(4,3),1,F(3,4),1],[1,F(3,4),1,F(4,3)]),
 'rhombus': ([F(4,3),F(3,4),F(4,3),F(3,4)],[1,1,1,1]),
 'square': ([1,1,1,1],[1,1,1,1]),
}
for name in (sel or shapes):
    p,q=shapes[name]
    J=Jets(4,N,p,q)
    clo=[str(c) for c in J.closure_eqs()]
    t=time.time(); eq=J.equations(); st=time.time()-t
    print('=== %s p=%s q=%s closure=%s q2*q4=%s (series %.1fs)'%(name,p,q,clo,q[1]*q[3],st),flush=True)
    polys=[]
    for n in range(1,N+1):
        polys+=[x for x in eq.get(n,[]) if not x.is_zero()]
        names=sorted([x for x in J.jetnames if int(x[2:])<=n+1],key=lambda x:(-int(x[2:]),int(x[1])))
        body='ideal G=std(I); print("dim "+string(dim(G))+" mult "+string(mult(G)));\n'
        try: out,tt=run_singular(ideal_script(names,polys,body,order='('+','.join(['dp(4)']*n)+')'),timeout=600)
        except Exception as e: out,tt='TIMEOUT',600
        print('   order %d: %s   (%d eqs, Singular %.1fs)'%(n,out.strip().replace('\n',' '),len(polys),tt),flush=True)
        if 'dim -1' in out: break
