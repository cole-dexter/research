import math, sys
# C(A,B) = #{i,j>=1 : (i/A)^2+(j/B)^2 < 1}, integers, exact: i^2 B^2 + j^2 A^2 < A^2 B^2
def C(A,B):
    tot=0
    AB2=A*A*B*B
    for i in range(1,A):
        r=AB2-i*i*B*B  # need j^2 A^2 < r
        # max j with j^2*A^2 < r
        j=math.isqrt((r-1)//(A*A)) if r>0 else 0
        while (j+1)*(j+1)*A*A<r: j+=1
        while j>0 and j*j*A*A>=r: j-=1
        tot+=j
    return tot
M=int(sys.argv[1])
worst=(1e9,None)
for A in range(1,M+1):
    for B in range(A,M+1):
        c=C(A,B)
        bound=math.pi*(A+B-1)**2/16
        marg=bound-c
        if marg<worst[0]: worst=(marg,(A,B,c,bound)); 
        if marg<=0: print("FAIL",A,B,c,bound)
print(worst)
print("by P")
for P in list(range(2,40))+[60,100,200,400,600]:
    best=(1e18,None)
    for A in range(1,P//2+1):
        B=P-A
        c=C(A,B); bound=math.pi*(A+B-1)**2/16
        if bound-c<best[0]: best=(bound-c,A,B,c)
    print(P,round(best[0],3),best[1:])
