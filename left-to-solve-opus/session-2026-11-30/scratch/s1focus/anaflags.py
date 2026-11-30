import pickle
from fractions import Fraction as Fr
from dfs4 import cpe
fl=pickle.load(open('w12_dfs4_flags.pkl','rb'))
print(len(fl), set(f[0] for f in fl), set(f[2] for f in fl))
rows=[]
for f in fl:
    ch=f[1]
    lo=Fr(1);hi=Fr(1)
    for (p,t,fx) in ch:
        r=Fr(cpe(p,t),p**t); hi*=r; lo*= r if fx else Fr(p*p,p*p+p+1)
    # q2 ~ where lo*rho(q) > 1/3 : 1-1/q ~ 1/(3lo) -> q ~ 1/(1-1/(3lo))
    q2=float(1/(1-Fr(1,3)/lo)); q1=float(1/(1-Fr(1,3)/hi))
    nfree=sum(1 for (p,t,fx) in ch if not fx)
    rows.append((q2,q1,nfree,[(p,t,int(fx)) for p,t,fx in ch]))
rows.sort()
for r in rows: print('%.3e %.3e free=%d'%(r[0],r[1],r[2]), r[3])
