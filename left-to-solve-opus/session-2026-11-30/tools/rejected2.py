import json,subprocess,collections,time,sys
auth=collections.Counter()
for f in ['/tmp/claude-0/openprs_all.tsv','/tmp/claude-0/openprs_recent.tsv']:
    try:
        for l in open(f):
            p=l.rstrip('\n').split('\t')
            if len(p)>=4: auth[p[1]]+=1
    except FileNotFoundError: pass
handles=[h for h,c in auth.most_common(40) if h!='cole-dexter']
states=collections.defaultdict(list)
for h in handles:
    r=subprocess.run(['curl','-s','-m','30',f'https://lefttosolve.com/api/pending?handle={h}'],capture_output=True,text=True)
    try: d=json.loads(r.stdout)
    except Exception: print('bad',h,r.stdout[:80],file=sys.stderr); time.sleep(5); continue
    for s in d.get('submissions',[]): states[s['id']].append((s['state'],h,s.get('pr')))
    time.sleep(1.5)
json.dump(states,open('/tmp/claude-0/sub_states.json','w'))
c=collections.Counter(st for v in states.values() for st,_,_ in v); print(c)
cand=[i for i,v in states.items() if v and all(st=='rejected' for st,_,_ in v)]
print(len(states),'ids;',len(cand),'only-rejected')
open('/tmp/claude-0/rejected_only.txt','w').write('\n'.join(sorted(cand)))
