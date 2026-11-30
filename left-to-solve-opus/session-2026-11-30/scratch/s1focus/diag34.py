import pickle,sys,time
import dfs8
fl=pickle.load(open('w12_dfs4_flags.pkl','rb'))
class S2(dfs8.Search):
    def window(s,*a):
        r=super().window(*a); s.wins.append(r); return r
S=S2(3,1,2,12,True); S.wins=[]
idx=int(sys.argv[1])
S.maxnodes=S.nodes+int(sys.argv[2]); S.bmax=10**9
t=time.time()
try: S.beyond(fl[idx][1],S.ADM[-1]+1)
except RuntimeError as e: print('stop',e)
print('nodes',S.nodes,'bnodes',S.bnodes,'time',round(time.time()-t,1),'wins',len(S.wins))
import collections
w=[q2-q1 for q1,q2 in S.wins]
print('max width',max(w),'n>2000',sum(1 for x in w if x>2000), 'sample',S.wins[:5], S.wins[-5:])
print('exact',S.exact)
