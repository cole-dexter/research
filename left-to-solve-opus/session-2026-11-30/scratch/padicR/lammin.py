from cub import c_pe
from sympy import primerange
# For component R=q^b (q odd prime = 2 mod 3, b !=1 mod 3), cofactor A odd, k = 0 mod 3, k odd:
# y = k c(A) satisfies y c(R) = 2 mod R, y odd, y = 0 mod 3.  Lambda_A = (y delta(R) - 2(R-1))/R.
# compute minimal positive Lambda over admissible y.
for q in [5,11,17,23,29,41,47,53,59,71,83,89,101]:
    row=[]
    for b in [2,3,5,6,8,9,11,12]:
        R=q**b; cR=c_pe(q,b); dR=R-cR
        y0=(2*pow(cR,-1,R))%R
        # class mod 6R: y = y0 mod R, y odd, y=0 mod 3
        best=None
        for t in range(6):
            y=y0+t*R
            if y%2==1 and y%3==0:
                # minimal y in this class mod 6R with Lambda>0
                yy=y
                while (yy*dR-2*(R-1))<=0: yy+=6*R
                # also smaller ones (y- 6R) not positive? ensure minimal positive
                while yy-6*R>0 and ((yy-6*R)*dR-2*(R-1))>0: yy-=6*R
                L=(yy*dR-2*(R-1))
                assert L%R==0
                best=L//R
        row.append((b, best, best>= q*q-1, round(best/dR,3)))
    print(q,row)
