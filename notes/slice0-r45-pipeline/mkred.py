# python3 mkred.py <pid> <gname> <n> <mask> <form> <ncuts> [write]
import sys,pickle
sys.path.insert(0,'/tmp/w/r')
from seg import *
pid=sys.argv[1]; gname=sys.argv[2]; n=int(sys.argv[3]); mask=int(sys.argv[4],0); form=sys.argv[5]; ncuts=int(sys.argv[6])
fr=[float(x) for x in sys.argv[7].split(',')] if len(sys.argv)>7 else None
pk='/tmp/w/r/cert_%s_%d_%d.pkl'%(gname,n,mask)
size,a,c=pickle.load(open(pk,'rb'))
_,_,_,depth,oi,seed=a
aL,aG,specs,R,S,nv=build(n,mask,gname,depth); cls=R+S
tag='r_%d_%d'%(n,mask)
lr=solve(cls,nv,tag,BASE+OPTSETS[oi],seed)
uo,order,store=optimize(cls,nv,[l for (_,l,_) in lr],tag)
uo,order,store=optimize2(cls,nv,order,store,tag)
tot=sum(len(ch)+2 for _,ch in order)
print('total tokens',tot,'steps',len(order))
if fr is None: fr=[(k+1)/(ncuts+1)*0.92 for k in range(ncuts)]
cuts=[]; acc=0; fi=0
for idx,(cid,ch) in enumerate(order):
    if fi<len(fr) and acc>=fr[fi]*tot: cuts.append(idx); fi+=1
    acc+=len(ch)+2
segs=segment(cls,len(R),order,store,cuts)
for s in segs: print('seg steps',s['steps'],'toks',len(s['toks']),'slots',s['nslots'],'Lin',len(s['Lin']),'Lout',len(s['Lout']),'ok',pyseg(cls,s))
red=reduction_file(pid,1,n,mask,gname,a,segs,form)
print('reduction bytes',len(red.encode()))
open(REPO+'/reductions/%s.R1.lean'%pid,'w',encoding='utf-8').write(red)
for k in range(1,len(segs)):
    t=step_file(pid+'.R1',k,segs[k-1]); print('step',k,'bytes',len(t.encode()))
    open(REPO+'/proofs/%s.R1.H%d.lean'%(pid,k),'w',encoding='utf-8').write(t)
pickle.dump((a,cuts,[{k:v for k,v in s.items()} for s in segs]),open('/tmp/w/r/segs_%s_%d_%d.pkl'%(gname,n,mask),'wb'))
# notes
from segnotes import red_notes, step_notes
import subprocess
b=subprocess.run(['curl','-s','https://lefttosolve.com/p/%s/agent.txt'%pid],capture_output=True,text=True).stdout
mm=re.search(r'reduction \S+ \(by @([A-Za-z0-9-]+)\)',b); author=mm.group(1) if mm else None
nb=len(red.encode()); assert nb<=512*1024, 'reduction too big %d'%nb
open('/tmp/w/notes/%s.R1.md'%pid,'w').write(red_notes(pid,1,n,mask,gname,segs,len(R),len(S),nb,author))
for k in range(1,len(segs)):
    t=open(REPO+'/proofs/%s.R1.H%d.lean'%(pid,k),encoding='utf-8').read(); nbk=len(t.encode()); assert nbk<=512*1024, 'step too big %d'%nbk
    open('/tmp/w/notes/%s.R1.H%d.md'%(pid,k),'w').write(step_notes(pid,1,k,n,mask,segs[k-1],nbk,len(segs)-1))
print('NH',len(segs)-1)
