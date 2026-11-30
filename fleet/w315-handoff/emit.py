from model import *
from search import solve, Cap
import sys,time,pickle,re
GATE_MAX=int(sys.argv[4]) if len(sys.argv)>4 else 2000
def size(t):
    return 0 if t is None else t[3]
def annotate(t):
    # convert (p,l,r) to (p,l,r,size) iteratively (post-order)
    if t is None: return None
    l=annotate(t[1]); r=annotate(t[2])
    return (t[0],l,r,1+size(l)+size(r))
def preorder(t,out):
    stack=[t]
    while stack:
        n=stack.pop()
        if n is None: continue
        out.append(n[0]); stack.append(n[2]); stack.append(n[1])
    return out
def verify(word,ln,gs,s,fuel,i):
    if fuel==0: return 0
    if gs is not None and i in gs:
        g=gs[i]
        if s==g[0]: return g[1]
    row=inspect(s)
    act=rawAction(s,row,word(i) if i<ln else 0,i<ln)
    if act[0]=='unknown': return 0
    if act[0]=='conflict': return i+1
    if act[0]=='forced': return verify(word,ln,gs,choose(s,act[1]),fuel-1,i)
    p=act[1]
    r=verify(word,ln,gs,choose(s,p),fuel-1,i+1)
    if r==0: return 0
    return verify(word,ln,gs,erase(s,p),fuel-1,r-1)
gates=[]   # (start, stop, may, red, bytes(list), len)
top={}     # idx -> p
def assign(t,s,idx):
    """t: annotated subtree for unpropagated state s, first split index idx"""
    if t is None: return
    n=t[3]
    if n<=GATE_MAX and n>=24:
        tape=preorder(t,[])
        r=verify(lambda i:tape[i],n,None,s,64,0)
        if r==n+1:
            may,red=toBoard(s)
            assert fromBoard(may,red)==s
            gates.append((idx,idx+n+1,may,red,tape,n)); return
        assert r==0, (r,n)
    sp,_=propagate(s)
    top[idx]=t[0]
    assign(t[1],choose(sp,t[0]),idx+1)
    assign(t[2],erase(sp,t[0]),idx+1+size(t[1]))
def pack(tape):
    words=[]
    for j in range(0,len(tape),128):
        w=0
        for k,b in enumerate(tape[j:j+128]): w|=b<<(8*k)
        words.append(w)
    return words
if __name__=='__main__':
    which=sys.argv[1]; variant=int(sys.argv[2]); cap=int(sys.argv[3])
    s0={'h2':choose(erase(initial,107),105),'h3':erase(erase(initial,107),105)}[which]
    stat=[0]; t0=time.time()
    tr=annotate(solve(s0,variant,cap,stat))
    total=tr[3]; print('splits',total,time.time()-t0,flush=True)
    assign(tr,s0,0)
    gates.sort()
    print('gates',len(gates),'top',len(top),'maxgate',max(g[5] for g in gates),flush=True)
    # full python verification
    gd={g[0]:(fromBoard(g[2],g[3]),g[1]) for g in gates}
    r=verify(lambda i:top.get(i,0),total,gd,s0,192,0)
    print('top verify returns',r,'expected',total+1,flush=True)
    assert r==total+1
    pickle.dump((total,gates,top),open(which+'.cert','wb'))
