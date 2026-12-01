# closed fronts with exactly 3 cusps, no inflection, tangent rotation 3*pi: do they self-intersect?
import numpy as np
from tricusp_si import selfint
N=1200; th=np.arange(N)*3*np.pi/N
for c in [-1.5,-2,-3,-4,-4.8]:
    comps=[(5/3,1.0),(1/3,c)]
    h=sum(a*np.cos(q*th)/(1-q*q) for q,a in comps); hp=sum(-a*q*np.sin(q*th)/(1-q*q) for q,a in comps)
    R=sum(a*np.cos(q*th) for q,a in comps); s=np.sign(R)
    ns=int((s[1:]*s[:-1]<0).sum())+int(-s[0]*s[-1]<0)
    p=np.stack([h*np.cos(th)-hp*np.sin(th),h*np.sin(th)+hp*np.cos(th)],1)
    print("c=",c,"sign changes of R per period 3pi:",ns,"self-intersections:",selfint(p))
