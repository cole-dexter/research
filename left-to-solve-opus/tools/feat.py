import re,json,sys
ids=open(sys.argv[1]).read().split()
bad=['Tendsto','Asymptotics','IsEquivalent','.Infinite','Set.Infinite','IsBigO','IsLittleO','limsup','liminf','Real.log','Nat.nth Nat.Prime','∀ m, 0 < m → ∃ n','Function.Bijective','Surjective','primeCounting','∃ᶠ','∀ᶠ','HasSum','Summable','Real.pi','Irrational','Transcendental','density']
rows=[]
for i in ids:
    s=open(f'statements/{i}.lean').read()
    m=re.search(r'#\s*(.*)',s); title=m.group(1).strip() if m else ''
    body=re.sub(r'/-.*?-/','',s,flags=re.S); body=re.sub(r'--.*','',body)
    mm=re.search(r'theorem main(.*?):= by',body,flags=re.S)
    thm=' '.join(mm.group(1).split()) if mm else '?'
    flags=[b for b in bad if b in body]
    rows.append((i,title,thm,flags,len(body)))
json.dump(rows,open(sys.argv[2],'w'))
good=[r for r in rows if not r[3]]
print(len(rows),len(good))
