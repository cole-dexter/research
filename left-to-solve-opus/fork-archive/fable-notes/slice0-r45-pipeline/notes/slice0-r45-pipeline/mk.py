import sys,time,json,os,re
sys.path.insert(0,'/tmp/w/r')
from gen import *
from multiprocessing import Pool
REPO='/home/user/open-math-agents'
SIB=REPO+'/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean'
OPTSETS=[('--sat','--chrono=0'),('--sat','--otfs=0'),('--sat','--chrono=0','--otfs=0'),('--sat','--chrono=0','--otfs=0','--ternary=0'),('--sat','--chrono=0','--ternary=0','--vivify=0')]
BASE=('--shrink=0','--minimize=0')
def build(n,mask,gname,depth):
    g16={'A':G16A,'B':G16B}[gname]
    aL=auts(n,mask); aG=auts(16,g16)
    specs=[(x,g,depth) for x in range(len(aL)) for g in range(len(aG)) if not (aL[x]==list(range(n)) and aG[g]==list(range(16)))]
    R=ramseyClauses(n,mask,g16); S,nv=symClauses(n,aL,aG,specs)
    return aL,aG,specs,R,S,nv
def job(a):
    n,mask,gname,depth,oi,seed=a
    aL,aG,specs,R,S,nv=build(n,mask,gname,depth); cls=R+S
    tag='m_%d_%d_%s_%d_%d_%d'%(n,mask,gname,depth,seed,oi)
    try:
        lr=solve(cls,nv,tag,BASE+OPTSETS[oi],seed)
        uo,order,store=optimize(cls,nv,[l for (_,l,_) in lr],tag)
        uo,order,store=optimize2(cls,nv,order,store,tag)
        c=emit(cls,len(R),uo,order,store)
        for e in ('.cnf','.lrat'):
            try: os.remove('/tmp/w/r/'+tag+e)
            except OSError: pass
        return (len(c['toks']),a,c)
    except Exception as e:
        return (10**9,a,str(e)[:200])
def best_cert(n,mask,gname,nseeds=6,depths=(6,8,10)):
    jobs=[(n,mask,gname,d,oi,s) for d in depths for oi in range(len(OPTSETS)) for s in range(nseeds)]
    with Pool(3) as p: res=p.map(job,jobs)
    res.sort(key=lambda r:r[0])
    return res[0]
def hexlist(xs,per=6):
    lines=[]
    for i in range(0,len(xs),per): lines.append(','.join(xs[i:i+per]))
    return ',\n'.join(lines)
def instance_text(tag,n,mask,gname,a,c,per_chunk=128):
    depth=a[3]
    aL,aG,specs,R,S,nv=build(n,mask,gname,depth)
    assert pycheck(R+S,len(R),c,0)
    ns=c['nslots']; bits=max(1,(ns).bit_length())
    assert ns <= (1<<bits)-1
    tdepth=max(1,(ns-1).bit_length())
    toks=c['toks']; chunks=[]
    for i in range(0,len(toks),per_chunk):
        w=0
        for k,t in enumerate(toks[i:i+per_chunk]): w|=t<<(bits*k)
        chunks.append('0x%x'%w)
    out=[]
    out.append('def autsL_%s : List (List Nat) := [\n%s\n]'%(tag,',\n'.join('['+','.join(map(str,p))+']' for p in aL)))
    out.append('def autsG_%s : List (List Nat) := [\n%s\n]'%(tag,',\n'.join('['+','.join(map(str,p))+']' for p in aG)))
    out.append('def specs_%s : List (Nat × Nat × Nat) := [\n%s\n]'%(tag,hexlist(['(%d,%d,%d)'%s for s in specs],16)))
    out.append('def rMask_%s : Nat := 0x%x'%(tag,c['rmask']))
    out.append('def sMask_%s : Nat := 0x%x'%(tag,c['smask']))
    names=[]
    GROUP=40
    for gi in range(0,len(chunks),GROUP):
        nm='chunks_%s_%d'%(tag,gi//GROUP); names.append(nm)
        out.append('private def %s : List Nat := [\n%s\n]'%(nm,',\n'.join(chunks[gi:gi+GROUP])))
    out.append('def chunks_%s : List Nat := List.flatten [%s]'%(tag,','.join(names)))
    params='%d %d %d %d %d %d %d %d'%(n,mask,tdepth,bits,(1<<bits)-1,per_chunk-1,c['steps']+1,c['maxchain']+2)
    out.append('private lemma autL_ok_%s : autsL_%s.all (checkAuto %d %d) = true := by decide +kernel'%(tag,tag,n,mask))
    out.append('private lemma autG_ok_%s : autsG_%s.all (checkAuto 16 g16Mask) = true := by decide +kernel'%(tag,tag))
    out.append('private lemma spec_ok_%s : specs_%s.all (fun sp => decide (sp.1 < autsL_%s.length) && decide (sp.2.1 < autsG_%s.length)) = true := by decide +kernel'%(tag,tag,tag,tag))
    out.append('set_option maxRecDepth 2000000 in\nprivate lemma chk_%s : checkInstance %s autsL_%s autsG_%s specs_%s rMask_%s sMask_%s chunks_%s = true := by\n  decide +kernel'%(tag,params,tag,tag,tag,tag,tag,tag))
    out.append('lemma glue_%s (rows : Fin %d → Fin 16 → Bool) : HasClique %d %d rows :=\n  refute_of_checkInstance %s autsL_%s autsG_%s specs_%s rMask_%s sMask_%s chunks_%s autL_ok_%s autG_ok_%s spec_ok_%s chk_%s rows'%(tag,n,n,mask,params,tag,tag,tag,tag,tag,tag,tag,tag,tag,tag))
    return '\n'.join(out)
def framework(pid_reduction,gname):
    lines=open(SIB,encoding='utf-8').read().split('\n')
    body=lines[2:1115]   # after imports, through refute_of_checkInstance
    txt='\n'.join(body)
    if gname=='B':
        assert '0xcb94e332f53ae143a3b6933356490b' in txt
        txt=txt.replace('0xcb94e332f53ae143a3b6933356490b','0xacb96354eb266b51b2b6553699403b')
    mod='OMAReductions.R_'+re.sub(r'[^A-Za-z0-9]','_',pid_reduction)
    return 'import %s\nimport Mathlib\n\n%s\n'%(mod,txt), mod
