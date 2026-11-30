import sys,time
from dfs2 import *
W=int(sys.argv[1]); mn=int(sys.argv[2])
t=time.time()
S=Search(3,1,2,W,True,LIM=10**6,cross=True,maxnodes=mn)
try:
    S.run(); print('COMPLETE')
except RuntimeError as e: print('nodelimit')
print('W=',W,'nodes',S.nodes,'leaves',S.leaves,'flags',len(S.flags),'sols',S.sols,'time',time.time()-t)
for f in S.flags[:10]: print(f)
