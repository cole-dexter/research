# python3 do_step.py <id> <gname> <n> <mask> <form> [nseeds]  -> writes proof file + notes; uses cert pickle if present
import sys,pickle
sys.path.insert(0,'/tmp/w/r')
from mk import *
from notes import notes
pid=sys.argv[1]; gname=sys.argv[2]; n=int(sys.argv[3]); mask=int(sys.argv[4],0); form=sys.argv[5]; nseeds=int(sys.argv[6]) if len(sys.argv)>6 else 4
m=re.match(r'(.*\.R\d+)\.H(\d+)$',pid); red,k=m.group(1),m.group(2)
pk='/tmp/w/r/cert_%s_%d_%d.pkl'%(gname,n,mask)
if os.path.exists(pk): size,a,c=pickle.load(open(pk,'rb'))
else:
    size,a,c=best_cert(n,mask,gname,nseeds); pickle.dump((size,a,c),open(pk,'wb'))
print('cert',size,a,'steps',c['steps'],'slots',c['nslots'])
fw,mod=framework(red,gname)
inst=instance_text('g0',n,mask,gname,a,c,per_chunk=256)
arg='(fun i j => w.val.testBit (16 * i.val + j.val))' if form=='w' else 'rows'
final='''theorem OMA.solution : OMA.R_%s.H%s := by
  intro %s
  have hc := OMA.R45.glue_g0 %s
  dsimp only [OMA.R45.HasClique, OMA.R45.edgeBit] at hc
  exact hc
'''%(mod.split('R_',1)[1],k,'w' if form=='w' else 'rows',arg)
txt=fw+'\n'+inst+'\n\nend OMA.R45\n\n'+final
nb=len(txt.encode())
if nb>512*1024: print('TOO BIG',nb); sys.exit(3)
open(REPO+'/proofs/'+pid+'.lean','w',encoding='utf-8').write(txt)
aL,aG,specs,R,S,nv=build(n,mask,gname,a[3])
open('/tmp/w/notes/'+pid+'.md','w',encoding='utf-8').write(notes(pid,k,n,mask,gname,c,a,len(R),len(S),len(aL),len(aG),nb,form))
print('wrote',nb,'bytes')
