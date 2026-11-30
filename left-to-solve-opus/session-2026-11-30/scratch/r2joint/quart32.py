# integer roots p>=2 of the (3,2) quartic P_{m,j}(p)=0, any integers m>=1 (or <=0), j != 0
import numpy as np
def P(p,m,j):
    return (2*j-m*m)*p**4-(j*m+2*j+4*m)*p**3+(2*m*m+2*m-4-j*m)*p**2+(4*m+4-2*j)*p+(j*m-j*j-m*m-2*m)
sols=[]
for m in range(-60,400):
    for j in range(-400,(m*m)//2+2000):
        if j==0: continue
        co=[2*j-m*m,-(j*m+2*j+4*m),2*m*m+2*m-4-j*m,4*m+4-2*j,j*m-j*j-m*m-2*m]
        if co[0]==0:
            co=co[1:]
        r=np.roots(co)
        for z in r:
            if abs(z.imag)<1e-6 and z.real>1.5:
                p=int(round(z.real))
                if P(p,m,j)==0: sols.append((p,m,j))
print(len(sols)); print(sols[:50])
