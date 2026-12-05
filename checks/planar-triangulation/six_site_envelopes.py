from fractions import Fraction
from itertools import product


def require(claim, msg):
    if not claim:
        raise ArithmeticError(msg)


for t, b, k, goal in [(6, 4, 2, {}), (7, 3, 3, {4: [(5, -7)], 6: [(2, -19), (3, -3), (5, -3), (6, -19)]})]:
    q = lambda z: z*z-t*z+2*t+(b+k-1)*(k-1)
    r = lambda z: q(z) % (2*t)
    bad = {}
    for d in range(b+1,t):
        for z in range(t):
            slack = b*b-d*d+2*(r(z+d)+r(z))
            if slack < 0:
                bad.setdefault(d,[]).append((z,slack))
    require(bad==goal, 'residue obstruction')
    print('t, b, k, bad residue/slack pairs:', t,b,k,bad)

B={(0,0),(1,0),(2,7),(1,1),(1,2),(1,3)}
A={(0,0),(0,1)}
for j in range(21):
    C={(x+u,y+v) for x,y in A for u,v in B}
    g=len(C)-len(A)
    require(g==7*j+7 and len(A)==2+7*j*(j+1)//2,'dilate size')
    require((g*g-7*g+24)//14==len(A)-1,'cardinal counterexample')
    A=C
print('21 direct sumset checks of the triangular family passed')
