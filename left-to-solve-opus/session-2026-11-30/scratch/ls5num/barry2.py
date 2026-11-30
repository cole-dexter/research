from sympy import Matrix, factorial, Rational
N=14
# b * P = 1 + x y, P = 1 - x - y + 3xy - x y^2 - x^2 y + x^2 y^2
P={(0,0):1,(1,0):-1,(0,1):-1,(1,1):3,(1,2):-1,(2,1):-1,(2,2):1}
R={(0,0):1,(1,1):1}
b={}
for s in range(2*N):
    for i in range(0,s+1):
        j=s-i
        if i>=N or j>=N: continue
        val=R.get((i,j),0)
        for (di,dj),c in P.items():
            if (di,dj)==(0,0): continue
            if i-di>=0 and j-dj>=0:
                val-=c*b.get((i-di,j-dj),0)
        b[(i,j)]=val
for i in range(6): print([b[(i,j)] for j in range(8)])
def robbins(n):
    p=Rational(1)
    for i in range(n): p*=factorial(3*i+1)/factorial(n+i)
    return p
for n in range(0,N):
    M=Matrix(n+1,n+1,lambda i,j: (-1)**j*b[(i,j)])
    print(n, M.det(), robbins(n))
