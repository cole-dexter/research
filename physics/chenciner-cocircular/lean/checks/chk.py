from fractions import Fraction as Fr
import random, math
def g(t): return (3*t+4)/(4*t*t*(t+1)**2)
def f(t): return (3*t-1)/(4*t*t*(t+1)**2)
be=Fr(7,10)
E2 = sum(be*g(j*be) for j in range(1,9)) + Fr(1,128)/be**2 - sum(g(Fr(j)) for j in range(1,9)) - Fr(13,9)*Fr(3,10)
print("E'' =",E2,float(E2))
E = sum(f(Fr(j))+be*g(j*be) for j in range(1,9))+(1+1/be**2)/128-Fr(9,4)+Fr(3,2)*be
print("paper E",E, float(E), float(E+Fr(3,10)/18))
# W checks
def W(x):
    return sum(max(x-j,0) for j in range(0,int(max(x,0))+2))
def Wc(x):
    if x<0: return 0
    m=math.floor(x); return (m+1)*x-m*(m+1)/2
random.seed(1)
bad=0
for _ in range(20000):
    x=random.uniform(-2,9); assert abs(W(x)-Wc(x))<1e-9
    a=random.uniform(-1,10); s=random.uniform(.05,5); s2=s+random.uniform(0,3)
    if s*s*W(a/s) > s2*s2*W(a/s2)+1e-9: bad+=1
    if s2*s2*W(a/s2-1) > s*s*W(a/s-1)+1e-9: bad+=1
print("W monotonic bad",bad)
# T: triangle quadrature with random separated sources (general index version)
def G(d,z): return d*d*W(z/d-1)
worst=-1e9
for _ in range(20000):
    d=random.uniform(.2,2)
    m=random.randint(1,7); t=[]; cur=0
    gaps=[random.choice([d, d*random.uniform(1,3)])]+[random.uniform(.05,2.5) for _ in range(m-1)]
    for gp in gaps:
        cur+=gp; t.append(cur)
    q=[]
    for i in range(m):
        s=t[i]-(t[i-1] if i>0 else 0); h=(t[i+1]-t[i]) if i<m-1 else 1e9
        cap=min(s,h); q.append(cap if random.random()<.6 else cap*random.random())
    for _ in range(20):
        z=random.uniform(0,t[-1]+3)
        v=sum(qi*max(z-ti,0) for qi,ti in zip(q,t))-G(d,z)
        worst=max(worst,v)
print("T worst violation",worst)
