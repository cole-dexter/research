import sys
sys.path.insert(0,'/tmp/claude-0/wf/scratch')
from base import cpe
from sympy import isprime
n=0; sols=[]
for line in sys.stdin:
    if 'SOLUTION' in line: print(line.strip()); sols.append(line); continue
    if not line.startswith("CAND"): continue
    parts=dict(x.split('=',1) for x in line.split()[1:])
    s=int(parts['s']); q=int(parts['q'])
    fac=[tuple(map(int,t.split('^'))) for t in parts['fac'].strip(',').split(',')]
    n+=1
    if not isprime(q): continue
    Qp=1;c=1
    for p,e in fac: Qp*=p**e; c*=cpe(p,e)
    X=s+2; A=X*c
    g=q*q+q+1; den=A*q*q-g*s*Qp
    for eps,cls in ((q*q+1,2),(q+1,0)):
        num=2*g-A*eps
        if den==0 or num%den: continue
        v=num//den; f=0
        while v>1 and v%q==0: v//=q; f+=1
        if v==1 and f>=2 and f%3==cls and A*cpe(q,f)==s*Qp*q**f+2:
            sols.append((fac,q,f,s)); print("SOLUTION",fac,q,f,s)
print("checked",n,"solutions",sols)
