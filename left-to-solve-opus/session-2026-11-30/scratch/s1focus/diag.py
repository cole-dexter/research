import sys,time,pickle
from par7 import Splitter
import dfs7
W=12
S=Splitter(3,1,2,W,True,split=16).run()
tasks=S.tasks
print('tasks',len(tasks),flush=True)
G=dfs7.Search(3,1,2,W,True,maxnodes=10**12)
heavy=[]
t0=time.time()
for idx in range(int(sys.argv[1]),int(sys.argv[2])):
    ch,krem=tasks[idx]
    G.nodes=0; G.maxnodes=int(sys.argv[3])
    t=time.time()
    try:
        G.dfs(ch,krem); st='ok'
    except RuntimeError: st='LIMIT'
    dt=time.time()-t
    if st=='LIMIT' or dt>5: print(idx,st,G.nodes,round(dt,1),ch,krem,flush=True); heavy.append(idx)
print('heavy',heavy,'time',round(time.time()-t0),flush=True)
