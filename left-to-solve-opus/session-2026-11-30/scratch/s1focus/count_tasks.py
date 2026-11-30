import sys,time
from par import Splitter
W=int(sys.argv[1])
for split in [10,14,18,22]:
    t=time.time()
    S=Splitter(3,1,2,W,True,split=split).run()
    print('W',W,'split',split,'pre-nodes',S.nodes,'tasks',len(S.tasks),'time',round(time.time()-t,1),flush=True)
