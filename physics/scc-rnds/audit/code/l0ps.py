import spectrum2 as S, numpy as np
seen=[]
for re in (2.0,3.0,4.0,5.0,6.0):
    for im in (-2.0,-3.0,-4.0):
        z=S.newton(0, complex(re,im), 600)
        if z is not None and z.real>0.5 and not any(abs(z-s)<1e-8 for s in seen): seen.append(z)
print(sorted(seen,key=lambda z:-z.imag))
