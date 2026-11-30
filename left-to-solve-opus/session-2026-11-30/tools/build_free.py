import json,re,subprocess,collections,os
R='/home/user/open-math-agents'
def sh(*a): return subprocess.run(a,capture_output=True,text=True,cwd=R).stdout
sh('git','fetch','-q','--depth','1','upstream','main')
st=set(l[len('statements/'):-5] for l in sh('git','ls-tree','--name-only','upstream/main','statements/').split() if l.endswith('.lean'))
pf=set(l[len('proofs/'):-5] for l in sh('git','ls-tree','--name-only','upstream/main','proofs/').split() if l.endswith('.lean'))
red=collections.defaultdict(list)
for l in sh('git','ls-tree','--name-only','upstream/main','reductions/').split():
    m=re.match(r'reductions/(.+?)\.R(\d+)\.lean$',l)
    if m: red[m.group(1)].append(l)
unproved=sorted(st-pf)
# open PR titles
direct=collections.defaultdict(list); other=collections.defaultdict(list)
idre=re.compile(r'[A-Za-z0-9_.\'-]+')
for l in __import__('itertools').chain(open('/tmp/claude-0/openprs_now.tsv'),open('/tmp/claude-0/openprs_now2.tsv')):
    p=l.rstrip('\n').split('\t')
    if len(p)<4: continue
    num,login,created,title=p[0],p[1],p[2],p[3].strip()
    t=re.sub(r'^(proof|prove|proofs|disproof|solution|statement)[:\s]+','',title,flags=re.I).strip()
    toks=idre.findall(t)
    for tok in toks:
        if tok in st:
            direct[tok].append((num,login,created,title))
        else:
            m=re.match(r'(.+?)\.R\d+(\..*)?$',tok)
            if m and m.group(1) in st: other[m.group(1)].append((num,login,created,title))
free=[i for i in unproved if not [x for x in direct.get(i,[]) if x[1]!='cole-dexter']]
print('statements',len(st),'proofs',len(pf),'unproved',len(unproved),'free(no direct open PR by others)',len(free),'free but with others reduction/step PRs',sum(1 for i in free if other.get(i)),'free with merged reductions',sum(1 for i in free if red.get(i)))
rows=[]
for i in free:
    rows.append({'id':i,'cat':i.split('-')[0] if '-' in i else i.split('.')[0],'reductions':red.get(i,[]),'step_prs':[x[0]+':'+x[1] for x in other.get(i,[])][:5]})
json.dump(rows,open('/tmp/claude-0/wf/free.json','w'))
print(collections.Counter(r['cat'] for r in rows).most_common(15))
# formal-conjectures (upstream) targets: catalogue ids without statements/ files
items=json.load(open('/tmp/claude-0/rev/open_unsolved.json'))
fc=[x for x in items if x['id'] not in st and x['id'] not in pf and '(not formalized)' not in (x.get('source') or '')]
fcfree=[x for x in fc if not [y for y in direct.get(x['id'],[]) if y[1]!='cole-dexter']]
# direct titles for FC ids: rebuild index by exact title token
tt=collections.defaultdict(list)
for l in __import__('itertools').chain(open('/tmp/claude-0/openprs_now.tsv'),open('/tmp/claude-0/openprs_now2.tsv')):
    p=l.rstrip('\n').split('\t')
    if len(p)>=4: tt[p[3].strip()].append(p[1])
fcfree=[x for x in fc if not [u for u in tt.get(x['id'],[]) if u!='cole-dexter']]
print('FC unsolved targets',len(fc),'FC free',len(fcfree), collections.Counter(x['source'] for x in fcfree).most_common(8))
json.dump([{'id':x['id'],'source':x['source'],'title':x['title'],'difficulty':x['difficulty']} for x in fcfree],open('/tmp/claude-0/wf/fc_free.json','w'))
