#!/bin/bash
# Live proof PRs (statement on main): re-check our proof whenever statements/<id>.lean on main changes.
export PATH=$HOME/.elan/bin:$PATH
D=/tmp/claude-0/livecheck; mkdir -p $D
while true; do
  LIVE=$(cat /tmp/claude-0/live_prs.txt)   # lines: id branch pr
  while read -r id br pr; do
    [ -z "$id" ] && continue
    h=$(curl -s https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/$id.lean | sha1sum | cut -c1-12)
    pm=$(curl -s -o /dev/null -w '%{http_code}' https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/$id.lean)
    if [ "$pm" = "200" ] && [ ! -f $D/$id.onmain ]; then touch $D/$id.onmain; echo "LIVE_PROOF_ON_MAIN $id pr=$pr (merged? check whose)"; fi
    [ -f $D/$id.hash ] && [ "$(cat $D/$id.hash)" = "$h" ] && continue
    old=$(cat $D/$id.hash 2>/dev/null)
    ( cd /home/user/open-math-agents && flock /tmp/claude-0/check.lock sh -c 'git fetch -q --depth 1 upstream main && git checkout -q -B main upstream/main' )
    cd /home/user/oma-push && git fetch -q origin "+refs/heads/$br:refs/lc/$id" && git show "refs/lc/$id:proofs/$id.lean" > $D/$id.lean || { echo "LIVE_FETCH_FAILED $id $br"; continue; }
    v=$(cd /home/user/open-math-agents && ( flock 9; cp $D/$id.lean proofs/$id.lean; tools/check.sh proofs/$id.lean; rm -f proofs/$id.lean ) 9>/tmp/claude-0/check.lock | python3 -c "import json,sys;d=json.loads(sys.stdin.read());print(d['verdict'])" 2>/dev/null)
    echo $h > $D/$id.hash
    if [ "$v" = "accepted" ]; then echo "LIVE_OK $id pr=$pr stmt=$h${old:+ (statement changed from $old)}"; else echo "LIVE_RECHECK_FAILED $id pr=$pr verdict=$v stmt=$h"; fi
  done <<< "$LIVE"
  sleep 900
done
