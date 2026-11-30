import sys,itertools,subprocess,os
sys.path.insert(0,'/tmp/w/r')
from gen import *
from sub import submask,canon
CAD=os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical')
cache={}
def unsat(k,mask,g16):
    key=(k,canon(mask,k),g16)
    if key in cache: return cache[key]
    R=ramseyClauses(k,mask,g16); write_cnf('/tmp/w/r/ss.cnf',R,k*16)
    r=subprocess.run([CAD,'-q','-t','120','/tmp/w/r/ss.cnf'],capture_output=True,text=True)
    cache[key]={10:False,20:True}.get(r.returncode,None); return cache[key]
gname=sys.argv[1]; g16={'A':G16A,'B':G16B}[gname]
for spec in sys.argv[2:]:
    n,mask=spec.split(':'); n=int(n); mask=int(mask)
    res=[]
    for k in range(4,n):
        for verts in itertools.combinations(range(n),k):
            sm=submask(mask,verts)
            if unsat(k,sm,g16): res.append((k,verts,sm,canon(sm,k)))
    mins=[r for r in res if r[0]==min(x[0] for x in res)] if res else []
    print(n,mask,'UNSAT subgraphs:',len(res),'smallest:',[(r[0],r[1],r[3]) for r in mins][:6],flush=True)
