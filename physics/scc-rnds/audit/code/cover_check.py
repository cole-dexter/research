# Independent exact-rational check that the paper's disc records cover [0,R_l] x [-3/5,0] (units kappa_-).
import json
from fractions import Fraction as F
RL=[F(126,5),F(20),F(152,5),F(204,5),F(256,5),F(306,5),F(358,5),F(82),F(462,5),F(514,5)]
D='../replay_work/certificates/ld_out/'
tot=0
for l in range(10):
    discs=[]
    for line in open(D+f'l{l}.jsonl'):
        d=json.loads(line)
        if d['kind'] in ('cover','rouche') and d.get('pass'):
            discs.append((F(d['cx']),F(d['cy']),F(d['eps']),d['kind']))
    tot+=sum(1 for d in discs if d[3]=='cover')
    # grid from all tangent/extreme coordinates is not enough for discs; use rect records instead and verify rect subset disc
    rects=[]
    for line in open(D+f'l{l}.jsonl'):
        d=json.loads(line)
        if d['kind']=='cover' and d.get('pass'):
            x0,x1,y0,y1=map(F,d['rect']); cx,cy,e=F(d['cx']),F(d['cy']),F(d['eps'])
            assert all((x-cx)**2+(y-cy)**2<=e*e for x in (x0,x1) for y in (y0,y1)), 'rect not in disc'
            rects.append((x0,x1,y0,y1))
    if l==0:
        # Rouche disc D(0,2/5): the inscribed rectangle [0,1/5]x[-3/10,0] has corners within 2/5 ? (zero at 0 allowed there)
        assert F(1,5)**2+F(3,10)**2 < F(2,5)**2
        rects.append((F(0),F(1,5),F(-3,10),F(0)))
    xs=sorted(set([r[0] for r in rects]+[r[1] for r in rects]+[F(0),RL[l]])); ys=sorted(set([r[2] for r in rects]+[r[3] for r in rects]+[F(-3,5),F(0)]))
    holes=0
    for i in range(len(xs)-1):
        if xs[i]<0 or xs[i+1]>RL[l]: continue
        for j in range(len(ys)-1):
            if ys[j]<F(-3,5) or ys[j+1]>0: continue
            mx,my=(xs[i]+xs[i+1])/2,(ys[j]+ys[j+1])/2
            if not any(r[0]<=mx<=r[1] and r[2]<=my<=r[3] for r in rects): holes+=1
    print('l',l,'R',RL[l],'cover discs',sum(1 for d in discs if d[3]=='cover'),'holes',holes,'max x covered',max(r[1] for r in rects))
print('total cover discs',tot)
