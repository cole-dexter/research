from exp_b4 import *
import sys
R=sp.Rational
P,B=polys_for(1,1,R(7,2),R(5,3))
names=[str(v) for v in VARS]+['T']
sat=sys.argv[1]
code='ring R=32003,(%s),dp;\noption(redSB);\nideal I=\n%s,\nT*r12*r34*p*q*(%s)-1;\nideal G=std(I);\nprint("dim="+string(dim(G))+" vdim="+string(vdim(G)));\nquit;\n'%(','.join(names),',\n'.join(str(x).replace('**','^') for x in P),sat)
open('b4b.sing','w').write(code)
import subprocess,time
t=time.time()
try: out=subprocess.run(['Singular','-q','b4b.sing'],capture_output=True,text=True,timeout=int(sys.argv[2])).stdout.strip()
except subprocess.TimeoutExpired: out='TIMEOUT'
print('saturation by',sat,'->',out,'%.1fs'%(time.time()-t))
