import sys
sys.path.insert(0,'/tmp/claude-0/wf/scratch')
from base import cpe
from sympy import isprime
n=0; sols=[]
for line in sys.stdin:
    if line.startswith("PRIMEPOWER"): print(line); sols.append(line); continue
    if not line.startswith("CAND"): continue
    d=dict(x.split('=') for x in line.split()[1:])
    p,e,s,q=int(d['p']),int(d['e']),int(d['s']),int(d['q'])
    n+=1
    if not isprime(q): continue
    X=s+2; A=X*cpe(p,e); Qp=p**e
    g=q*q+q+1; den=A*q*q-g*s*Qp
    for eps,cls in ((q*q+1,2),(q+1,0)):
        num=2*g-A*eps
        if den==0 or num%den: continue
        v=num//den; f=0
        while v>1 and v%q==0: v//=q; f+=1
        if v==1 and f>=2 and f%3==cls and A*cpe(q,f)==s*Qp*q**f+2:
            sols.append((p,e,q,f,s)); print("SOLUTION",p,e,q,f,s)
print("checked",n,"solutions",sols)
