import sympy as sp
exec(open('/tmp/claude-0/wf/scratch/r2pp/pat.py').read().split("if __name__")[0])
S=setup(5,3); d=S['d'];Nk=S['Nk'];Nv=S['Nv'];Nw=S['Nw']
C53=sp.expand(p**8 - p**7 - p**6 + p**5 - p**3*q - p**2*q**2 + p**2*q - p**2 + p*q - q**5 + q**4 - q**3 + 2*q**2 - q + 1)
NH=sp.expand(-4*C53)   # H = NH/d
print('check H:', sp.expand(Nk**2-2*Nk*d-Nv*Nw - NH*d)==0)
NJ3=sp.expand(NH*Nw+8*d**2)  # J3 = NJ3/d^2
NJ1=sp.expand(4*Nv*d**2-(2*p*d-Nk)**3)  # J1 = NJ1/d^3
print('NJ3 factor:',sp.factor(NJ3))
print('NJ1 deg',sp.Poly(NJ1,p,q).total_degree(), 'd^3 deg', 3*sp.Poly(d,p,q).total_degree())
import pickle
pickle.dump(dict(d=d,Nk=Nk,Nv=Nv,Nw=Nw,NH=NH,NJ3=NJ3,NJ1=NJ1),open('j53.pkl','wb'))
