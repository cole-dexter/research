"""Lagrange-Albouy-Chenciner reduced equations (Moeckel arXiv:2407.17812, eq. (5)) in sympy.
Standard coordinates: b_ij=r_ij^2, g_ij=e_ij^T G e_ij, d_ij=|V_i-V_j|^2, rho_ij=e_in^T R e_jn (i<j<n).
We use r_ij as the basic variable (b_ij=r_ij^2)."""
import sympy as sp, itertools
def setup(n, masses=None):
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    rp=[(i,j) for i in range(n-1) for j in range(i+1,n-1)]
    m = list(masses) if masses is not None else list(sp.symbols('m1:%d'%(n+1),positive=True))
    r={p:sp.Symbol('r%d%d'%(p[0]+1,p[1]+1),positive=True) for p in pairs}
    g={p:sp.Symbol('g%d%d'%(p[0]+1,p[1]+1)) for p in pairs}
    d={p:sp.Symbol('d%d%d'%(p[0]+1,p[1]+1)) for p in pairs}
    rho={p:sp.Symbol('rho%d%d'%(p[0]+1,p[1]+1)) for p in rp}
    R=lambda i,j: r[(min(i,j),max(i,j))]
    A=sp.zeros(n,n)
    for i in range(n):
        for j in range(n):
            if i!=j: A[i,j]=m[i]/R(i,j)**3
    for j in range(n): A[j,j]=-sum(A[i,j] for i in range(n) if i!=j)
    def sym(dic,f=lambda x:x):
        M_=sp.zeros(n,n)
        for (i,j),v in dic.items(): M_[i,j]=M_[j,i]=-f(v)/2
        return M_
    Bh=sym(r,lambda x:x**2); Gh=sym(g); Dh=sym(d)
    Rh=sp.zeros(n,n)
    for (i,j),v in rho.items(): Rh[i,j]=v; Rh[j,i]=-v
    e=lambda i,j: sp.Matrix([1 if k==i else (-1 if k==j else 0) for k in range(n)])
    rhs={}
    for p in pairs:
        i,j=p; E=e(i,j)
        rhs[r[p]]=g[p]/r[p]
        rhs[g[p]]=d[p]+sp.Rational(1,2)*(E.T*(Bh*A+A.T*Bh)*E)[0]
        rhs[d[p]]=(E.T*(Gh*A+A.T*Gh)*E)[0]+(E.T*(A.T*Rh-Rh*A)*E)[0]
    for p in rp:
        i,j=p
        rhs[rho[p]]=sp.Rational(1,2)*(e(i,n-1).T*(Bh*A-A.T*Bh)*e(j,n-1))[0]
    Mt=sum(m)
    I=sum(m[i]*m[j]*r[(i,j)]**2 for i,j in pairs)/Mt
    Id=2*sum(m[i]*m[j]*g[(i,j)] for i,j in pairs)/Mt
    K=sum(m[i]*m[j]*d[(i,j)] for i,j in pairs)/(2*Mt)
    U=sum(m[i]*m[j]/r[(i,j)] for i,j in pairs)
    # angular momentum squared (sum over planes) Casimir
    P=sp.eye(n)-sp.Matrix(m)*sp.ones(1,n)/Mt
    mu=sp.diag(*m)
    Bc=P.T*Bh*P; Cc=P.T*(Gh+Rh)*P; Dc=P.T*Dh*P
    L2=(mu*Bc*mu*Dc).trace()-(mu*Cc*mu*Cc).trace()
    return dict(n=n,m=m,pairs=pairs,rp=rp,r=r,g=g,d=d,rho=rho,rhs=rhs,I=I,Id=Id,K=K,U=U,L2=L2,A=A,Bh=Bh,Gh=Gh,Dh=Dh,Rh=Rh)
def ddt(expr,S):
    return sum(sp.diff(expr,v)*f for v,f in S['rhs'].items())
def coords_from_state(S,X,V):
    """X,V: lists of numpy vectors. returns substitution dict."""
    import numpy as np
    n=S['n']; sub={}
    for (i,j) in S['pairs']:
        dx=X[i]-X[j]; dv=V[i]-V[j]
        sub[S['r'][(i,j)]]=float(np.sqrt(dx@dx)); sub[S['g'][(i,j)]]=float(dx@dv); sub[S['d'][(i,j)]]=float(dv@dv)
    for (i,j) in S['rp']:
        a=X[i]-X[n-1]; b=X[j]-X[n-1]; va=V[i]-V[n-1]; vb=V[j]-V[n-1]
        # R=(C-C^T)/2, C=X^T V ; e_in^T R e_jn = (a.vb - b.va)/2
        sub[S['rho'][(i,j)]]=float((a@vb-b@va)/2)
    return sub
