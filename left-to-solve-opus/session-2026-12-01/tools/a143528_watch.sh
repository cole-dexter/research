#!/bin/bash
# a143528: our fresh PR waits on CydeWeys #160781 (older, legit) and #109159 (filed early). Logs state changes and main presence.
L=/tmp/claude-0/a143528_watch.log; prev=""
while true; do
  s=""
  for n in 160781 109159; do
    r=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr $n" --jq ".items[] | select(.number==$n) | \"#\(.number)=\(.state):merged=\(.pull_request.merged_at // \"-\"):labels=\([.labels[].name]|join(\",\")):comments=\(.comments)\"" 2>/dev/null)
    s="$s ${r:-#$n=?}"; sleep 8
  done
  onm=$(git -C /tmp/claude-0/dupwrepo cat-file -e refs/remotes/upstream/main:proofs/oeis-a143528.lean 2>/dev/null && echo on_main || echo not_on_main)
  sol=$(curl -s --max-time 20 https://lefttosolve.com/api/problems/oeis-a143528 | python3 -c "import sys,json
try: s=json.load(sys.stdin).get('solution') or {}; print((s.get('handle') or '-')+':'+((s.get('pr_url') or '').split('/')[-1] or '-'))
except Exception: print('?')")
  cur="$s proof=$onm solution=$sol"
  if [ "$cur" != "$prev" ] && ! printf '%s' "$cur" | grep -q '=?'; then echo "A143528_STATE $(date -u +%FT%TZ)$cur" >> $L; prev=$cur; fi
  sleep 600
done
