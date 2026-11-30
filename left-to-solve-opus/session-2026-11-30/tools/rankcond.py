import re,glob,os,sys
K=int(sys.argv[1]); START=int(sys.argv[2]); TSV=sys.argv[3]
meta={}
for l in open(TSV):
    p=l.rstrip('\n').split('\t')
    if len(p)>=4: meta.setdefault(p[3].strip(),[]).append((int(p[0]),p[1]))
done=set()
for f in glob.glob('/tmp/claude-0/mlane/spn*.txt'):
    for l in open(f):
        m=re.match(r'\s*([a-z0-9.\-]+)',l)
        if m: done.add(m.group(1))
fast={'oeis-a270668','oeis-a264613','oeis-a226729','oeis-a299322','oeis-a333331','mo-327692','oeis-a228781','oeis-a290694','mo-460960','oeis-a362730','oeis-a309420'}
ours=set(l.split()[0] for l in open('/tmp/claude-0/our_proof_prs.txt'))|set(l.split()[0] for l in open('/tmp/claude-0/our_stmt_prs.txt'))
bad=['Tendsto','Asymptotics','IsEquivalent','IsBigO','IsLittleO','limsup','liminf','∃ᶠ','∀ᶠ','atTop','Filter.','Irrational','Transcendental','Summable','HasSum','deriv','∫','MeasureTheory','density']
rows=[]
for fn in glob.glob('/tmp/claude-0/cond/*.lean'):
    i=os.path.basename(fn)[:-5]
    if i in done or i in fast or i in ours or i not in meta: continue
    prs=sorted(meta[i]); n,u=prs[0]
    if u=='cole-dexter': continue
    t=open(fn).read()
    m=re.search(r'#\s*(.*)',t); title=m.group(1)[:90] if m else ''
    body=re.sub(r'/-.*?-/','',t,flags=re.S); body=re.sub(r'--.*','',body)
    mm=re.search(r'theorem main(.*?):=',body,flags=re.S)
    thm=' '.join(mm.group(1).split()) if mm else ''
    sc=-4*len([b for b in bad if b in body])
    if re.search(r'Dickson|HypothesisH|Hypothesis|Schinzel|HardyLittlewood|Cramer|Bunyakovsky',body): sc+=4
    if 'PowerSeries' in body: sc+=2
    if '=' in thm and not re.search(r'≠|<|>|≤|≥',thm): sc+=1
    if len(body)<350: sc-=2
    rows.append((sc,i,n,u,len(prs),title,thm[:140]))
rows.sort(key=lambda r:(-r[0],r[2]))
print(len(rows))
for k in range(K):
    sl=rows[k::K]
    if not sl: continue
    with open(f'/tmp/claude-0/mlane/spn{START+k}.txt','w') as f:
        for sc,i,n,u,c,title,thm in sl:
            f.write(f'{i} | statementPR #{n} by {u} | {title} | {thm}\n')
