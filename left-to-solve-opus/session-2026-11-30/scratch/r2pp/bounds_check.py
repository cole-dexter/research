def B33(p,q): return p**5 - 2*p**4*q - p**4 - p**3*q**3 + 2*p**3*q**2 + 2*p**3*q - p**3 + 2*p**2*q**3 - 2*p**2*q**2 - p**2*q + 2*p**2 - 2*p*q**4 + 2*p*q**3 - p*q**2 - p*q + p + q**5 - q**4 - q**3 + 2*q**2 + q - 2
def d33(p,q): return p**3*(q**2-1)+(q**3-q**2+1)*(p**2-1)
def C55(p,q): return p**8 - p**7 - p**6 + p**5 + p**3*q**2 - 2*p**3 + p**2*q**3 - p**2*q**2 - p**2*q + p**2 - p*q**2 + 2*p + q**8 - q**7 - q**6 + q**5 - 2*q**3 + q**2 + 2*q - 1
def d55(p,q): return p**5*(q**4-q**2+q-1)+(q**5-q**4+q**2-q+1)*(p**4-p**2+p-1)
def C53(p,q): return p**8 - p**7 - p**6 + p**5 - p**3*q - p**2*q**2 + p**2*q - p**2 + p*q - q**5 + q**4 - q**3 + 2*q**2 - q + 1
def d53(p,q): return p**5*(q**2-1)+(q**3-q**2+1)*(p**4-p**2+p-1)
def M53(p,q): return p**6*q**2 - p**6 - p**5*q**2 + p**5 - p**3*q**3 + p**3*q**2 - p**3 + p**2*q**3 - p**2*q**2 + p**2 - p*q**3 + p*q**2 - p + 1
import math
mx=0
for p in list(range(41,200))+[1000,10007]:
    qmax=int((2*p**4)**(1/3))+1
    for q in ([*range(p+1,qmax+1)] if p<200 else [p+1,qmax//2,qmax]):
        if q**3>=2*p**4: continue
        r=abs(B33(p,q))/(p**3*q**3); mx=max(mx,r)
        assert d33(p,q)>=0.8*p*p*q*q*(p+q)
print('(3,3) max |B|/p^3q^3 for p>=41:',mx)
bad=0
for p in list(range(5,150)):
    q=p+1
    while 5*q**5-2*q**3<2*p**6:
        if not (d55(p,q) >= 35/36*p**5*q**4+0.8*p**4*q**5 and C55(p,q) < 0.171*p**5*q**4+0.307*p**4*q**5): bad+=1
        q+=1
print('(5,5) intermediate-bound failures:',bad)
bad=[]
for p in range(11,250):
    q=p+1
    while q**3<2*p**6:
        if 2*q**3>5*p**4:
            dv=d53(p,q)
            I = (2*q<=p*p) and (-dv<C53(p,q)) and (2*C53(p,q)<dv)
            II= (3*q>=p*p) and (dv<2*M53(p,q)<7*dv)
            if 2*q<=p*p and not I: bad.append(('I',p,q))
            if 3*q>=p*p and not II: bad.append(('II',p,q))
        q+= 1 if p<60 else max(1,q//2000)
print('(5,3) subregion failures (p>=11):',bad[:5],len(bad))
