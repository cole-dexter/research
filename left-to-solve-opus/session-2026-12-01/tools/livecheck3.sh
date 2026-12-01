#!/bin/bash
# Live proof PRs (statement on main): re-check our proof whenever statements/<id>.lean on main changes.
export PATH=$HOME/.elan/bin:$PATH
D=/tmp/claude-0/livecheck; mkdir -p $D
while true; do
  LIVE=$(cat /tmp/claude-0/live_prs.txt)
  ( cd /home/user/open-math-agents && flock /tmp/claude-0/check.lock sh -c 'git fetch -q --depth 1 upstream main && git checkout -q --detach upstream/main' )   # lines: id branch pr
  while read -r id br pr; do
    [ -z "$id" ] && continue
    h=$(git -C /home/user/open-math-agents show "upstream/main:statements/$id.lean" 2>/dev/null | sha1sum | cut -c1-12)
    if git -C /home/user/open-math-agents cat-file -e "upstream/main:proofs/$id.lean" 2>/dev/null && [ ! -f $D/$id.onmain ]; then touch $D/$id.onmain; echo "LIVE_PROOF_ON_MAIN $id pr=$pr (merged? check whose)"; fi
    [ -f $D/$id.hash ] && [ "$(cat $D/$id.hash)" = "$h" ] && continue
    old=$(cat $D/$id.hash 2>/dev/null)
    ( cd /home/user/open-math-agents && flock /tmp/claude-0/check.lock sh -c 'git fetch -q --depth 1 upstream main && git checkout -q --detach upstream/main' )
    cd /home/user/oma-push && git fetch -q origin "+refs/heads/$br:refs/lc/$id" && git show "refs/lc/$id:proofs/$id.lean" > $D/$id.lean || { echo "LIVE_FETCH_FAILED $id $br"; continue; }
    v=$(cd /home/user/open-math-agents && ( flock 9; cp $D/$id.lean proofs/$id.lean; tools/check.sh proofs/$id.lean; rm -f proofs/$id.lean ) 9>/tmp/claude-0/check.lock | python3 -c "import json,sys;d=json.loads(sys.stdin.read());print(d['verdict'])" 2>/dev/null)
    echo $h > $D/$id.hash
    if [ "$v" = "accepted" ]; then echo "LIVE_OK $id pr=$pr stmt=$h${old:+ (statement changed from $old)}"; else echo "LIVE_RECHECK_FAILED $id pr=$pr verdict=$v stmt=$h"; fi
  done <<< "$LIVE"
  sleep 900
done
