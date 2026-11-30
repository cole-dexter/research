import json,subprocess,collections,urllib.request,time,sys
auth=collections.Counter()
for f in ['/tmp/claude-0/openprs_all.tsv','/tmp/claude-0/openprs_recent.tsv']:
    try:
        for l in open(f):
            p=l.rstrip('\n').split('\t')
            if len(p)>=4: auth[p[1]]+=1
    except FileNotFoundError: pass
handles=[h for h,c in auth.most_common() if c>=3 and h!='cole-dexter']
print('handles',len(handles),file=sys.stderr)
rej=collections.defaultdict(list); states=collections.defaultdict(list)
for h in handles:
    try:
        d=json.loads(urllib.request.urlopen(f'https://lefttosolve.com/api/pending?handle={h}',timeout=30).read())
    except Exception as e:
        print('err',h,e,file=sys.stderr); continue
    for s in d.get('submissions',[]):
        states[s['id']].append((s['state'],h,s.get('pr')))
    time.sleep(0.3)
json.dump(states,open('/tmp/claude-0/sub_states.json','w'))
# ids where every known submission is rejected
cand=[i for i,v in states.items() if v and all(st=='rejected' for st,_,_ in v)]
print(len(states),'ids with submissions;',len(cand),'with only rejected submissions')
open('/tmp/claude-0/rejected_only.txt','w').write('\n'.join(sorted(cand)))
