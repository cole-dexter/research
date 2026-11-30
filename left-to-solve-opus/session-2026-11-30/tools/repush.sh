#!/bin/bash
# For each id:branch, once statements/<id>.lean is on upstream main, re-check our proof against it and push a follow-up commit.
export PATH=$HOME/.elan/bin:$PATH
while true; do
  PAIRS=$(cat /tmp/claude-0/pairs.txt)
  for pair in $PAIRS; do
    id=${pair%%:*}; br=${pair#*:}
    [ -f /tmp/claude-0/repush_done/$id ] && continue
    st=$(curl -s -o /dev/null -w '%{http_code}' https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/$id.lean)
    [ "$st" = "200" ] || continue
    echo "STATEMENT_MERGED $id"
    cd /home/user/open-math-agents && git fetch -q --depth 1 upstream main && flock /tmp/claude-0/check.lock git checkout -q -B main upstream/main
    cd /home/user/oma-push && git fetch -q origin "$br" && git show FETCH_HEAD:proofs/$id.lean > /tmp/claude-0/repush_$id.lean
    cp /tmp/claude-0/repush_$id.lean /home/user/open-math-agents/proofs/$id.lean
    v=$(cd /home/user/open-math-agents && flock /tmp/claude-0/check.lock tools/check.sh proofs/$id.lean | python3 -c "import json,sys;d=json.loads(sys.stdin.read());print(d['verdict'])" 2>/dev/null)
    rm -f /home/user/open-math-agents/proofs/$id.lean
    if [ "$v" != "accepted" ]; then echo "RECHECK_FAILED $id verdict=$v (statement may have been edited by reviewers)"; touch /tmp/claude-0/repush_done/$id; continue; fi
    # duplicate guards: a proof already on main (must be >=5% and 20 chars shorter), or a rival open PR by someone else
    pm=$(curl -s -o /tmp/claude-0/main_proof_$id.lean -w '%{http_code}' https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/$id.lean)
    if [ "$pm" = "200" ]; then
      res=$(python3 -I /home/user/open-math-agents/tools/prooflen.py /tmp/claude-0/main_proof_$id.lean /tmp/claude-0/repush_$id.lean | cut -d' ' -f1)
      if [ "$res" != "shorter" ]; then echo "HOLD_DUPLICATE $id (proof already on main; ours not shorter)"; touch /tmp/claude-0/repush_done/$id; continue; fi
    fi
    ours=$(awk -v i=$id '$1==i{print $2}' /tmp/claude-0/our_proof_prs.txt | tail -1); ours=${ours:-999999}
    rivals=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title \"$id\"" --jq ".items[] | select(.user.login != \"cole-dexter\" and .number < $ours) | \"\\(.number):\\(.user.login)\"" 2>/dev/null | tr '\n' ' ')
    if [ -n "$rivals" ]; then echo "HOLD_RIVAL $id rivals=[$rivals]"; touch /tmp/claude-0/repush_done/$id; continue; fi
    exec 8>/tmp/claude-0/push.lock; flock 8
    cd /home/user/oma-push && git checkout -q --detach FETCH_HEAD && git checkout -q -B "$br"
    printf '\n-- The statement statements/%s.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).\n' "$id" >> proofs/$id.lean
    git add proofs/$id.lean && git -c user.name="Cole Dexter" -c user.email="10732669+cole-dexter@users.noreply.github.com" commit -q -m "proof: $id (re-check after statement merge)" -m "Co-Authored-By: Opus 5.5 <noreply@github.com>"
    if git -c push.negotiate=true push -q origin "$br" 2>&1 | tail -2; then echo "REPUSHED $id $br $(git rev-parse --short HEAD) $(awk -v i=$id '$1==i{print "REOPEN_NEEDED pr=" $2}' /tmp/claude-0/closed_prs.txt)"; fi
    git checkout -q --detach origin/main; flock -u 8
    touch /tmp/claude-0/repush_done/$id
  done
  sleep 300
done
