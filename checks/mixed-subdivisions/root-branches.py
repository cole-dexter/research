"""Initial systems for the independent real-root counterexample on doubled seven-site supports."""
from fractions import Fraction as F

A=[(0,0),(16,6),(-14,12),(-4,-18)]
B=[(6,0),(-4,4),(-2,-6)]
heights_A=[-1,0,0,0]
heights_B=[0,F(-11,10),F(-3,10)]
signs_A=[1,-1,1,1]
signs_B=[1,-1,-1]
slopes=[(F(53,620),F(-19,310)),(F(7,80),F(-1,15)),(F(1,10),F(-1,12))]
assert all(x%2==y%2==0 for x,y in A+B) and len(set(slopes))==3

def tie(points,heights,signs,mu):
    values=[h-mu[0]*x-mu[1]*y for (x,y),h in zip(points,heights)]
    residuals=[v-min(values) for v in values]
    i,j=[i for i,r in enumerate(residuals) if r==0]
    assert signs[i]+signs[j]==0
    return [points[j][k]-points[i][k] for k in (0,1)],residuals

for mu,expected in zip(slopes,[124,-48,-72]):
    (x,y),a=tie(A,heights_A,signs_A,mu)
    (u,v),b=tie(B,heights_B,signs_B,mu)
    assert x*v-y*u==expected!=0
    print("Slope",*mu,"  residuals",*a,"and",*b,"  determinant",expected)
print("The implicit function theorem and parity give at least",4*len(slopes),
      "simple real branches.")
