import sys,pickle
sys.path.insert(0,'/tmp/w/r')
from mk import *
def cube_job(a):
    n,mask,gname,units,oi,seed=a
    g16={'A':G16A,'B':G16B}[gname]
    R=ramseyClauses(n,mask,g16)
    U=[((1<<v),0) if b else (0,(1<<v)) for v,b in units]
    cls=R+U; nv=n*16
    tag='c_%d_%d_%s_%d_%d_%d'%(n,mask,gname,abs(hash(tuple(units)))%100000,seed,oi)
    try:
        lr=solve(cls,nv,tag,BASE+OPTSETS[oi],seed)
        uo,order,store=optimize(cls,nv,[l for (_,l,_) in lr],tag)
        c=emit(cls,len(R),uo,order,store)
        for e in ('.cnf','.lrat'):
            try: os.remove('/tmp/w/r/'+tag+e)
            except OSError: pass
        return (len(c['toks']),a,c)
    except Exception as e:
        return (10**9,a,str(e)[:200])
if __name__=='__main__':
    gname=sys.argv[1]; n=int(sys.argv[2]); mask=int(sys.argv[3],0); nseeds=int(sys.argv[4]); units=eval(sys.argv[5])
    with Pool(1) as p: res=p.map(cube_job,[(n,mask,gname,units,oi,s) for oi in (0,2) for s in range(nseeds)])
    res.sort(key=lambda r:r[0])
    print(units,[r[0] for r in res], res[0][2]['steps'] if res[0][0]<10**9 else res[0][2])
