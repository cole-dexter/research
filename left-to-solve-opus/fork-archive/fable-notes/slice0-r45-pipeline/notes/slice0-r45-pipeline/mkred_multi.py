# python3 mkred_multi.py <pid> <gname> <n> <mask1,mask2>
import sys,pickle,subprocess
sys.path.insert(0,'/tmp/w/r')
from seg import *
from segnotes import red_notes, step_notes
pid=sys.argv[1]; gname=sys.argv[2]; n=int(sys.argv[3]); masks=[int(x) for x in sys.argv[4].split(',')]
insts=[]
for mask in masks:
    size,a,c=pickle.load(open('/tmp/w/r/cert_%s_%d_%d.pkl'%(gname,n,mask),'rb'))
    _,_,_,depth,oi,seed=a
    aL,aG,specs,R,S,nv=build(n,mask,gname,depth); cls=R+S
    tag='rm_%d_%d'%(n,mask)
    lr=solve(cls,nv,tag,BASE+OPTSETS[oi],seed)
    uo,order,store=optimize(cls,nv,[l for (_,l,_) in lr],tag)
    uo,order,store=optimize2(cls,nv,order,store,tag)
    tot=sum(len(ch)+2 for _,ch in order)
    # choose cuts near 0.48 and 0.96 minimizing live count in a window
    last={}
    for idx,(cid,ch) in enumerate(order):
        for h in ch: last[h]=idx
    born={cid:idx for idx,(cid,_) in enumerate(order)}
    import bisect
    pref=[0]
    for cid,ch in order: pref.append(pref[-1]+len(ch)+2)
    def live(b): return sum(1 for cid,i in born.items() if i<b and last.get(cid,-1)>=b)
    cuts=[]
    for f in (0.485,0.965):
        lo=bisect.bisect_left(pref,(f-0.012)*tot); hi=bisect.bisect_left(pref,(f+0.012)*tot)
        cand=range(lo,hi,max(1,(hi-lo)//40))
        cuts.append(min(cand,key=live))
    segs=segment(cls,len(R),order,store,cuts)
    print(mask,'total',tot)
    for s in segs: print('  seg steps',s['steps'],'toks',len(s['toks']),'slots',s['nslots'],'Lin',len(s['Lin']),'Lout',len(s['Lout']),'ok',pyseg(cls,s))
    insts.append((n,mask,gname,a,segs,len(R),len(S)))
red=reduction_file_multi(pid,1,[x[:5] for x in insts])
nb=len(red.encode()); print('reduction bytes',nb); assert nb<=512*1024, 'reduction too big'
open(REPO+'/reductions/%s.R1.lean'%pid,'w',encoding='utf-8').write(red)
b=subprocess.run(['curl','-s','https://lefttosolve.com/p/%s/agent.txt'%pid],capture_output=True,text=True).stdout
mm=re.search(r'reduction \S+ \(by @([A-Za-z0-9-]+)\)',b); author=mm.group(1) if mm else None
allsegs=[]
notes_txt=''
for ti,(n_,mask,gn,a,segs,nR,nS) in enumerate(insts):
    notes_txt+='\n\n---\n\n## Instance %s (graph mask %d): hypotheses H%d, H%d\n\n'%('ab'[ti],mask,2*ti+1,2*ti+2)+red_notes(pid,1,n,mask,gname,segs,nR,nS,nb,author).split('## Why a reduction')[1].replace('`baseF`','`baseF_%s`'%'ab'[ti]).replace('`seg1`','`seg%s1`'%'ab'[ti]).replace('`seg2`','`seg%s2`'%'ab'[ti]).replace('- H1:','- H%d:'%(2*ti+1)).replace('- H2:','- H%d:'%(2*ti+2))
head=red_notes(pid,1,n,masks[0],gname,insts[0][4],insts[0][5],insts[0][6],nb,author).split('## Why a reduction')[0].replace('2 hypotheses','4 hypotheses').replace('.H2`','.H4`').replace('H1..H2','H1..H4').replace('its 2 step proofs','its 4 step proofs')
open('/tmp/w/notes/%s.R1.md'%pid,'w').write(head+'The step lists two graphs; each has its own refutation, cut into three segments (two hypotheses + the final segment in `main`).'+notes_txt)
k=0
for ti,(n_,mask,gn,a,segs,nR,nS) in enumerate(insts):
    for j in (1,2):
        k+=1
        t=step_file2(pid+'.R1',k,segs[j-1],first=(j==1)); nbk=len(t.encode()); print('step',k,'bytes',nbk); assert nbk<=512*1024
        open(REPO+'/proofs/%s.R1.H%d.lean'%(pid,k),'w',encoding='utf-8').write(t)
        sn=step_notes(pid,1,k,n,mask,segs[j-1],nbk,4).replace('`baseF`','`baseF_%s`'%'ab'[ti]).replace('`seg1`','`seg%s1`'%'ab'[ti]).replace('`seg2`','`seg%s2`'%'ab'[ti]).replace('`seg0`','(nothing)')
        open('/tmp/w/notes/%s.R1.H%d.md'%(pid,k),'w').write(sn)
print('NH 4')
