import sys,time
from jets import Jets, rational_polygon
from flint import fmpq as F
k=int(sys.argv[1]); N=int(sys.argv[2])
sh={4:([0,F(3,4),F(5,2),-F(7,5)],[1,F(6,5)]),5:([0,F(1,3),F(6,5),F(7,2),-F(5,4)],[1,F(6,5),F(4,5)])}[k]
p,q=rational_polygon(k,*sh)
J=Jets(k,N,p,q); t=time.time(); eq=J.equations(); 
print('k',k,'N',N,'numeric-shape series time %.1fs'%(time.time()-t),'terms by order',{n:sum(len(x) for x in eq[n]) for n in sorted(eq)},flush=True)
