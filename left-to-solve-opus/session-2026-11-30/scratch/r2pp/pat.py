import sympy as sp
p,q=sp.symbols('p q')
def cpoly(x,e):
    t=1
    i=0
    while 3*i<e:
        m=e-3*i; t+=x**m-x**(m-1); i+=1
    return sp.expand(t)
def epoly(x,b):
    if b%3==2:
        n=(b-2)//2+1
        return sp.expand(2+2*x*sum((-x**2)**i for i in range(n)))
    elif b%3==0:
        n=b-2
        return sp.expand(2+2*x**2*sum((-x)**i for i in range(n)))
    raise ValueError
def Epoly(x,b):
    return {2:x**2+1,0:x+1}[b%3]
def setup(a,b):
    P=p**a;R=q**b;cP=cpoly(p,a);cR=cpoly(q,b)
    d=sp.expand(P*R-cP*cR)
    Nk=sp.expand(2*(P*R-1))
    # v=(k cP - e_b(q))/R  -> Nv = (cP*Nk - e_b(q)*d)/R
    Nv=sp.expand(cP*Nk-epoly(q,b)*d); Nv=sp.cancel(Nv/R); 
    Nw=sp.expand(cR*Nk-epoly(p,a)*d); Nw=sp.cancel(Nw/P)
    assert sp.Poly(Nv,p,q).is_polynomial if hasattr(sp.Poly(Nv,p,q),'is_polynomial') else True
    return dict(P=P,R=R,cP=cP,cR=cR,d=d,Nk=sp.expand(Nk),Nv=sp.expand(Nv),Nw=sp.expand(Nw))
if __name__=='__main__':
    for a,b in [(3,3),(5,5),(5,3)]:
        S=setup(a,b)
        print(a,b,'deg d',sp.Poly(S['d'],p,q).total_degree(),'Nv',sp.Poly(S['Nv'],p,q).total_degree(),'Nw',sp.Poly(S['Nw'],p,q).total_degree())
        # check Nv polynomial
        print('  Nv poly?', sp.denom(sp.together(S['Nv']))==1, sp.denom(sp.together(S['Nw']))==1)
