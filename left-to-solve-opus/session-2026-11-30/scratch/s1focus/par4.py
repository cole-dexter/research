# parallel driver over dfs4.Search: collect frontier nodes at a split depth, then process in a pool
import sys, time, pickle
from multiprocessing import Pool
import dfs4
class Splitter(dfs4.Search):
    def __init__(s,*a,split=6,**k):
        super().__init__(*a,**k); s.split=split; s.tasks=[]; s.depth=0
    def dfs(s,ch,krem):
        if s.depth>=s.split:
            s.tasks.append((ch,krem)); return
        s.depth+=1
        try: super().dfs(ch,krem)
        finally: s.depth-=1
G=None
def init(W):
    global G
    G=dfs4.Search(3,1,2,W,True)
def work(task):
    ch,krem=task
    G.nodes=0;G.leaves=0;G.sols=[];G.flags=[]
    G.dfs(ch,krem)
    return (G.nodes,G.leaves,G.sols,G.flags)
if __name__=='__main__':
    W=int(sys.argv[1]); split=int(sys.argv[2]); nproc=int(sys.argv[3])
    t=time.time()
    S=Splitter(3,1,2,W,True,split=split).run()
    print('W',W,'pre-nodes',S.nodes,'leaves',S.leaves,'sols',S.sols,'flags',len(S.flags),'tasks',len(S.tasks),flush=True)
    tot=S.nodes;lv=S.leaves;sols=list(S.sols);flags=list(S.flags)
    with Pool(nproc,initializer=init,initargs=(W,)) as pool:
        for i,(n,l,so,fl) in enumerate(pool.imap_unordered(work,S.tasks,chunksize=1)):
            tot+=n;lv+=l;sols+=so;flags+=fl
            if (i+1)%max(1,len(S.tasks)//50)==0: print('done',i+1,'/',len(S.tasks),'nodes',tot,'time',round(time.time()-t),flush=True)
    print('FINAL W=',W,'nodes',tot,'leaves',lv,'sols',sols,'flags',len(flags),'time',round(time.time()-t),flush=True)
    import pickle; pickle.dump(flags,open('w12_dfs4_flags.pkl','wb'))
    for f in flags[:5]: print(f)
