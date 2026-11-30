import json,datetime
rows=json.load(open('/tmp/claude-0/wf/pt_ranked.json'))
N=40
snap=datetime.datetime.utcnow().strftime('%Y-%m-%d %H:%M UTC')
lists=[[] for _ in range(N)]
for k,(s,i,m) in enumerate(rows): lists[k%N].append((i,m))
import subprocess
for k in range(N):
    with open(f'/tmp/claude-0/ptb/pt{k}.txt','w') as f:
        f.write(f'# PT list {k}: {len(lists[k])} ids, free as of open-PR snapshot {snap}; best first\n')
        for i,m in lists[k]: f.write(f'{i} | {m}\n')
print('lists',N,'sizes',min(len(l) for l in lists),max(len(l) for l in lists))
