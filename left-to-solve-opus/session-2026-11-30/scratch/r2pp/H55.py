import sympy as sp
from pat import *
for (a,b) in [(5,5),(5,3),(3,3)]:
    S=setup(a,b); d=S['d'];Nk=S['Nk'];Nv=S['Nv'];Nw=S['Nw']
    NH=sp.expand(Nk**2-2*Nk*d-Nv*Nw)
    print(a,b,'deg NH',sp.Poly(NH,p,q).total_degree(),'deg d^2',2*sp.Poly(d,p,q).total_degree())
    # H = NH/d^2 = ? leading behaviour
    f=sp.lambdify((p,q),NH/d**2)
    for (x,y) in [(101,103),(101,500),(1009,1100),(1009,5000),(10007,10009),(10007,100003)]:
        print('   ',x,y, float(sp.Rational(NH.subs({p:x,q:y}))/sp.Rational(d.subs({p:x,q:y}))**2))
