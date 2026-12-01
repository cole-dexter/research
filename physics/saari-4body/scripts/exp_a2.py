# planar n=3: zero-dimensionality of {I=1, Idot=0, U=u, K=u/2, U'=0, U''=0, planar minors, L2=w2}
import sympy as sp, sys, itertools, subprocess, time
sys.path.insert(0,'.')
from reduced import *
def gram(S):
    n=S['n']; e=lambda i: sp.Matrix([1 if k==i else (-1 if k==n-1 else 0) for k in range(n)])
    Eb=sp.Matrix.hstack(*[e(i) for i in range(n-1)])
    XX=Eb.T*S['Bh']*Eb; XV=Eb.T*(S['Gh']+S['Rh'])*Eb; VV=Eb.T*S['Dh']*Eb
    return sp.Matrix(sp.BlockMatrix([[XX,XV],[XV.T,VV]]))
def minors(Mx,k):
    N=Mx.shape[0]; out=[]
    for rows in itertools.combinations(range(N),k):
        for cols in itertools.combinations(range(N),k):
            if rows<=cols: out.append(sp.expand(Mx.extract(rows,cols).det()))
    return [x for x in out if x!=0]
def run(masses,u,w2,nder=2,char=0,label=''):
    S=setup(3,masses)
    vars_=list(S['r'].values())+list(S['g'].values())+list(S['d'].values())+list(S['rho'].values())
    eqs=[S['I']-1,S['Id'],S['U']-u,S['K']-sp.Rational(u)/2,S['L2']-w2]
    D=S['U']
    for k in range(nder):
        D=sp.cancel(ddt(D,S)); eqs.append(D)
    eqs+=minors(gram(S),3)
    polys=[sp.Poly(sp.expand(sp.fraction(sp.cancel(sp.together(e)))[0]),*vars_).clear_denoms()[1].as_expr() for e in eqs]
    T=sp.Symbol('T'); polys.append(T*sp.prod(S['r'].values())-1)
    names=[str(v) for v in vars_]+['T']
    code='ring R=%d,(%s),dp;\noption(redSB);\nideal I=\n%s;\nideal G=std(I);\nprint("dim="+string(dim(G))+" vdim="+string(vdim(G)));\nquit;\n'%(char,','.join(names),',\n'.join(str(p).replace('**','^') for p in polys))
    open('a2.sing','w').write(code); t=time.time()
    out=subprocess.run(['Singular','-q','a2.sing'],capture_output=True,text=True,timeout=1500).stdout.strip()
    print(label,'masses',masses,'u',u,'w2',w2,'char',char,'#eqs',len(polys),'->',out,'(%.1fs)'%(time.time()-t)); sys.stdout.flush()
R=sp.Rational
run([1,1,1],R(7,2),R(5,3),char=32003,label='equal')
run([1,2,3],R(17,2),R(5,3),char=32003,label='unequal')
run([1,1,1],R(7,2),R(5,3),char=0,label='equal Q')
