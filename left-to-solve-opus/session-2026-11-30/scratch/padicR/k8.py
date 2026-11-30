from sympy import *
g,c1=symbols('g c1')
K=8
D1=(12-K)*c1-2*K; Y=(c1+2)*(c1-8)+3*K
print(factor(D1), factor(Y))
for n,w in [(1,8),(2,4),(4,2),(8,1)]:
    c1v=solve(Eq(g**2*D1, w*Y),c1)
    print("n,w",n,w,"c1=",c1v)
    for cv in c1v:
        if cv==4: continue
        s=simplify(cv*g/w)
        pi=simplify((n+2*s**2)/(cv+2))
        disc=factor(simplify(s**2-4*pi))
        print("  sigma=",factor(s)," pi=",factor(pi)," disc=",disc, expand(simplify(s**2-4*pi)))
