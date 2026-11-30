import json,re,subprocess,glob,collections
R='/home/user/open-math-agents'
free=[r['id'] for r in json.load(open('/tmp/claude-0/wf/free.json')) if r['id'].startswith('oeis-') and not r['reductions']]
# statements text via cat-file --batch
p=subprocess.Popen(['git','cat-file','--batch'],cwd=R,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
inp=''.join(f'upstream/main:statements/{i}.lean\n' for i in free).encode()
out,_=p.communicate(inp)
texts={}; pos=0
for i in free:
    nl=out.index(b'\n',pos); hdr=out[pos:nl].split(); pos=nl+1
    if len(hdr)<3 or hdr[1]!=b'blob': continue
    n=int(hdr[2]); texts[i]=out[pos:pos+n].decode('utf-8','ignore'); pos+=n+1
prev=set()
for f in glob.glob('/tmp/claude-0/mlane/*.txt')+glob.glob('/tmp/claude-0/chunks/*.txt'):
    if '/audit' in f: continue
    prev|=set(re.findall(r'oeis-a\d{6}',open(f,errors='ignore').read()))
def mainof(t):
    m=re.search(r'theorem\s+main\b(.*?):=\s*by',t,re.S)
    return m.group(1) if m else ''
rows=[]
for i,t in texts.items():
    m=mainof(t); body=t
    s=0.0
    neg=[(r'Set\.Infinite|Infinite\b|∃ᶠ|Filter|Tendsto|atTop|𝓝|density|Real\.log|Real\.exp|Real\.pi|Irrational|Transcendental|Liouville',4),
         (r'(?i)prime|\bpr\b|primeFactors|minFac|factorization',2.5),(r'Nat\.nth|sInf|sSup|IsLeast|IsGreatest|Nat\.find',1.5),(r'Function\.Bijective|Surjective|Injective|BijOn|SurjOn',2),
         (r'Collatz|Goldbach|twin|perfect|Mersenne|Fermat',3)]
    pos_=[(r'PowerSeries|∑|Finset\.sum|Finset\.prod|∏',1.5),(r'∣|%|ModEq|≡',1),(r'∀\s*n\s*[:,]',0.5),(r'Nat\.fib|fib\b|choose|factorial|!',0.8),(r'\bdecide\b',1)]
    for pat,w in neg:
        if re.search(pat,m): s-=w
    for pat,w in pos_:
        if re.search(pat,m): s+=w
    if re.search(r'∀[^∃]*→\s*∃|∀\s*\w+\s*:\s*ℕ\s*,\s*∃',m): s-=1.5
    if '∃' not in m and re.search(r'\ba\s*\(?n|=',m) and re.search(r'∀',m): s+=1.0
    if re.search(r'[≤<]\s*\d{1,4}\b',m) and not re.search(r'∀\s*n\s*:\s*ℕ\s*,\s*\d',m): s+=0.5
    s-=len(m)/800.0
    if i in prev: s-=1.0
    rows.append((s,i,re.sub(r'\s+',' ',m).strip()[:220].replace('"',"'")))
rows.sort(reverse=True)
json.dump(rows,open('/tmp/claude-0/wf/pt_ranked.json','w'))
print(len(rows),'scored; prev-triaged',sum(1 for r in rows if r[1] in prev))
for r in rows[:12]: print(round(r[0],2),r[1],r[2][:150])
