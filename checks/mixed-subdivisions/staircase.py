"""Paper I, Section 7. Test the forced projection ranks for m=10.
A positive linear combination of strict inequalities rules out 40 changes
for the staircase with the prescribed triangulation.
"""
from collections import Counter
m=10
z=[(i//2,(i+1)//2) for i in range(2*m+1)]
p,q=(-1,m+1),(m+1,-1)
points=z+[p,q]
n=len(points)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
# The signs are chosen so that all three scores increase on the staircase.
scores=[[dot(v,w) for v in points] for w in ((1,1),(2,1),(1,2))]
ranks=[]
for row in scores:
    unique=sorted(set(row))
    assert unique==row[:2*m+1]
    ranks.append([unique.index(t) for t in row])
assert [row[-2:] for row in ranks]==[[10,10],[6,14],[14,6]]
caps=[20-i+j+k for i,j,k in zip(*ranks)]
assert max(caps)==40 and caps.count(40)==1 and caps[20]==40
print("Maximum path-length sums by possible anchor",caps)
for i in (1,2):
    assert all(Counter(ranks[i])[k]==1 for k in range(9,13))
assert scores[1][9:12]==[13,15,16]
assert [scores[2][k] for k in (-1,9,10)]==[9,14,15]
assert all(q[j]+12*z[11][j]==7*z[10][j]+6*z[12][j] for j in range(2))
# Each dictionary is a strictly positive form in the height variables.
# The final strict inequality comes from the lower edge through q and z11.
forms=[{9:1,10:-3,11:2}, {-1:1,9:-6,10:5}, {10:1,12:-1},
       {10:7,12:6,-1:-1,11:-12}]
assert all(sum(w*d.get(i,0) for w,d in zip((6,1,6,1),forms))==0
           for i in (-1,9,10,11,12))
print("Unique forced anchor z20. Positive combination (6,1,6,1) yields 0 > 0.")
