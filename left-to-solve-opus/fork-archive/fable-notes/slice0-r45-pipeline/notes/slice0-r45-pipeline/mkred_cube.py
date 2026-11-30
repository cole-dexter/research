# python3 mkred_cube.py <pid> <gname> <n> <mask> "<units [(r,c,b),..]>" [target_tokens_per_step]
import sys,pickle,subprocess
sys.path.insert(0,'/tmp/w/r')
from seg import *
from segnotes import red_notes, step_notes
pid=sys.argv[1]; gname=sys.argv[2]; n=int(sys.argv[3]); mask=int(sys.argv[4],0); units=eval(sys.argv[5])
per=int(sys.argv[6]) if len(sys.argv)>6 else 135000
g16={'A':G16A,'B':G16B}[gname]
R=ramseyClauses(n,mask,g16)
U=[((1<<(r*16+c)),0) if b else (0,(1<<(r*16+c))) for r,c,b in units]
cls=R+U; nv=n*16
def cj(a):
    oi,seed=a; tag='rc_%d_%d_%d_%d_%d'%(n,mask,abs(hash(str(units)))%99999,oi,seed)
    lr=solve(cls,nv,tag,BASE+OPTSETS[oi],seed)
    uo,order,store=optimize(cls,nv,[l for (_,l,_) in lr],tag)
    uo,order,store=optimize2(cls,nv,order,store,tag)
    for e in ('.cnf','.lrat'):
        try: os.remove('/tmp/w/r/'+tag+e)
        except OSError: pass
    return (sum(len(ch)+2 for _,ch in order),order,store)
with Pool(3) as p: res=p.map(cj,[(0,0),(2,1),(1,2)])
res.sort(key=lambda r:r[0]); tot,order,store=res[0]
print('total tokens',tot,'steps',len(order),'all',[r[0] for r in res])
nh=max(2,min(4,-(-(tot-30000)//per)))
if tot > 4*150000+120000: print('TOO BIG'); sys.exit(3)
fin_frac=min(0.12, 40000/tot) if nh<4 else max(0.05,(tot-4*148000)/tot)
fr=[(k+1)*(1-fin_frac)/nh for k in range(nh)]
import bisect
last={}
for idx,(cid,ch) in enumerate(order):
    for h in ch: last[h]=idx
born={cid:idx for idx,(cid,_) in enumerate(order)}
pref=[0]
for cid,ch in order: pref.append(pref[-1]+len(ch)+2)
def live(b): return sum(1 for cid,i in born.items() if i<b and last.get(cid,-1)>=b)
if nh==4:
    fin_frac=0.02; fr=[(k+1)*(1-fin_frac)/nh for k in range(nh)]
cuts=[]
for f in fr:
    lo=bisect.bisect_left(pref,(f-0.012)*tot); hi=bisect.bisect_left(pref,min(1.0,f+0.012)*tot)
    hi=min(hi,len(order)-1); cand=range(lo,max(hi,lo+1),max(1,(hi-lo)//30))
    cuts.append(min(cand,key=live))
segs=segment(cls,len(R),order,store,cuts)
for s in segs: print('seg steps',s['steps'],'toks',len(s['toks']),'slots',s['nslots'],'Lin',len(s['Lin']),'Lout',len(s['Lout']),'ok',pyseg(cls,s))
red=reduction_file_cube(pid,1,n,mask,gname,units,segs)
nb=len(red.encode()); print('reduction bytes',nb); assert nb<=512*1024
open(REPO+'/reductions/%s.R1.lean'%pid,'w',encoding='utf-8').write(red)
b=subprocess.run(['curl','-s','https://lefttosolve.com/p/%s/agent.txt'%pid],capture_output=True,text=True).stdout
mm=re.search(r'reduction \S+ \(by @([A-Za-z0-9-]+)\)',b); author=mm.group(1) if mm else None
rn=red_notes(pid,1,n,mask,gname,segs,len(R),len(U),nb,author)
rn=rn.replace('lex-leader symmetry clauses (same construction as in the sibling leaves; both are computed by functions\ndefined in the file, nothing is hidden in data)','unit clauses of the cube '+', '.join('x_(%d,%d) = %d'%(r,c,1 if b else 0) for r,c,b in units)+' (no symmetry breaking is used here: the cube is not invariant)')
rn=rn.replace('(1) replaces x by a lexicographically maximal element of its Aut(G) x Aut(H)-orbit (lemma `exists_lexmax_orbit`),\n(2) builds the assignment a (matrix entries, extended to the auxiliary symmetry variables) and proves that a\nsatisfies every clause of `baseF` (`ramseyClauses_sound`, `symClausesAux_sound`),','(1)-(2) builds the assignment a from the matrix entries and proves that a satisfies every clause of `baseF`\n(`ramseyClauses_sound` for the Ramsey clauses, the cube hypotheses for the unit clauses),')
rn=rn.replace('cannot be glued to','cannot be glued, inside the cube '+', '.join('x_(%d,%d) = %d'%(r,c,1 if b else 0) for r,c,b in units)+', to')
open('/tmp/w/notes/%s.R1.md'%pid,'w').write(rn)
for k in range(1,len(segs)):
    t=step_file(pid+'.R1',k,segs[k-1]); nbk=len(t.encode()); print('step',k,'bytes',nbk); assert nbk<=512*1024
    open(REPO+'/proofs/%s.R1.H%d.lean'%(pid,k),'w',encoding='utf-8').write(t)
    sn=step_notes(pid,1,k,n,mask,segs[k-1],nbk,len(segs)-1).replace('Ramsey clauses and lex-leader symmetry clauses','Ramsey clauses and the unit clauses of the cube')
    open('/tmp/w/notes/%s.R1.H%d.md'%(pid,k),'w').write(sn)
print('NH',len(segs)-1)
