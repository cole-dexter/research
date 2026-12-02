from exp_b4 import *
import subprocess, time
R=sp.Rational
P,B=polys_for(1,1,R(7,2),R(5,3))
names=[str(v) for v in VARS]+['T']
open('b4.ms','w').write(','.join(names)+'\n65521\n'+',\n'.join(str(x).replace('**','^') for x in P)+',\nT*r12*r34*p*q-1\n')
t=time.time()
try:
    subprocess.run(['msolve','-f','b4.ms','-o','b4.out','-t','1'],capture_output=True,text=True,timeout=float(sys.argv[1]))
    out=open('b4.out').read(); print('msolve finished in %.0fs; output head: %s'%(time.time()-t,out[:120].replace('\n',' ')))
except subprocess.TimeoutExpired: print('msolve TIMEOUT after %.0fs'%(time.time()-t))
