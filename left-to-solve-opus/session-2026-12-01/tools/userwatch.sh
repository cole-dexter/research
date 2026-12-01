#!/bin/bash
# Watch the user's tracked submissions: PR 123462 (A378980), 79844 (A339054), 79846 (A339053), profile open count.
state=/tmp/claude-0/userwatch_state.txt; touch $state
while true; do
  now=$(date -u +%H:%M)
  l=$(curl -s -m 30 'https://lefttosolve.com/api/ledger?pr=123462' | python3 -c 'import json,sys; d=json.load(sys.stdin); e=d.get("entry"); print("null" if not e else "merged_at="+str(e.get("merged_at"))+" polarity="+str(e.get("polarity")))' 2>/dev/null || echo ERR)
  p=$(gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr 123462' --jq '.items[]|select(.number==123462)|"state=\(.state) merged=\(.pull_request.merged_at) comments=\(.comments)"' 2>/dev/null || echo ERR)
  pend=$(curl -s -m 30 'https://lefttosolve.com/api/pending?handle=cole-dexter' | python3 -c 'import json,sys; d=json.load(sys.stdin); print(" ".join(s["state"] for s in d["submissions"] if s["pr"]==123462) or "absent")' 2>/dev/null || echo ERR)
  out=$(curl -s -m 60 'https://lefttosolve.com/api/solved?limit=30000' | python3 /tmp/claude-0/s/userwatch_solved.py 2>/dev/null || echo ERR)
  prof=$(curl -s -m 30 https://lefttosolve.com/a/cole-dexter | grep -oE '[0-9]+ open problems? solved' | head -1)
  cur="ledger123462=$l | pr=$p | desk=$pend | $out | profile=$prof"
  if ! echo "$cur" | grep -q ERR && [ "$cur" != "$(cat $state)" ]; then echo "$now USERWATCH_CHANGE $cur"; echo "$cur" > $state; fi
  sleep 600
done
