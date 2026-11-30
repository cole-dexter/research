#!/bin/bash
cd /home/user/open-math-agents
while true; do
  sleep 900
  git fetch -q --depth 1 upstream main 2>/dev/null || continue
  git ls-tree --name-only upstream/main statements/ | sed 's#statements/##;s#\.lean$##' > /tmp/claude-0/st_new.txt
  git ls-tree --name-only upstream/main proofs/ | sed 's#proofs/##;s#\.lean$##' > /tmp/claude-0/pr_now.txt
  python3 -I - <<'PY'
import json
ts={t['id'] for t in json.load(open('/tmp/claude-0/ts.json'))}
seen=set(open('/tmp/claude-0/st_seen.txt').read().split())
now=open('/tmp/claude-0/st_new.txt').read().split()
pr=set(open('/tmp/claude-0/pr_now.txt').read().split())
new=[s for s in now if s not in seen and s not in ts and s not in pr]
open('/tmp/claude-0/st_seen.txt','w').write('\n'.join(sorted(seen|set(now))))
with open('/tmp/claude-0/new_queue.txt','a') as f:
    for s in new: f.write(s+'\n')
print('NEW_STATEMENTS', len(new), ' '.join(new[:60]), flush=True)
PY
done
