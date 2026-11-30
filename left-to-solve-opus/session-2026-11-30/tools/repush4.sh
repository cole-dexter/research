#!/bin/bash
# v4 (fail-closed rival check):  private fetch refs (no shared FETCH_HEAD), real push status, ls-remote confirmation.
export PATH=$HOME/.elan/bin:$PATH
while true; do
  PAIRS=$(cat /tmp/claude-0/pairs.txt)
  ( cd /home/user/open-math-agents && flock /tmp/claude-0/check.lock sh -c 'git fetch -q --depth 1 upstream main && git checkout -q --detach upstream/main' )
  M=/home/user/open-math-agents
  for pair in $PAIRS; do
    id=${pair%%:*}; br=${pair#*:}
    [ -f /tmp/claude-0/repush_done/$id ] && continue
    git -C "$M" cat-file -e "upstream/main:statements/$id.lean" 2>/dev/null || continue
    echo "STATEMENT_MERGED $id"
    if ! ( cd /home/user/oma-push && git fetch -q origin "+refs/heads/$br:refs/rp/$id" ); then echo "FETCH_FAILED $id $br"; continue; fi
    ( cd /home/user/oma-push && git show "refs/rp/$id:proofs/$id.lean" ) > /tmp/claude-0/repush_$id.lean || { echo "SHOW_FAILED $id"; continue; }
    v=$(cd /home/user/open-math-agents && ( flock 9; cp /tmp/claude-0/repush_$id.lean proofs/$id.lean; tools/check.sh proofs/$id.lean; rm -f proofs/$id.lean ) 9>/tmp/claude-0/check.lock | python3 -c "import json,sys;d=json.loads(sys.stdin.read());print(d['verdict'])" 2>/dev/null)
    if [ "$v" != "accepted" ]; then echo "RECHECK_FAILED $id verdict=$v (statement on main differs or proof broken)"; touch /tmp/claude-0/repush_done/$id; continue; fi
    if git -C "$M" cat-file -e "upstream/main:proofs/$id.lean" 2>/dev/null; then git -C "$M" show "upstream/main:proofs/$id.lean" > /tmp/claude-0/main_proof_$id.lean; fi
    if git -C "$M" cat-file -e "upstream/main:proofs/$id.lean" 2>/dev/null; then
      res=$(python3 -I /home/user/open-math-agents/tools/prooflen.py /tmp/claude-0/main_proof_$id.lean /tmp/claude-0/repush_$id.lean | cut -d' ' -f1)
      if [ "$res" != "shorter" ]; then echo "HOLD_DUPLICATE $id (proof already on main; ours not shorter)"; touch /tmp/claude-0/repush_done/$id; continue; fi
    fi
    ours=$(awk -v i=$id '$1==i{print $2}' /tmp/claude-0/our_proof_prs.txt | tail -1); ours=${ours:-999999}
    rraw=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title \"$id\"" --jq "\"total=\\(.total_count)\", (.items[] | select(.user.login != \"cole-dexter\" and .number < $ours) | \"\\(.number):\\(.user.login)\")" 2>/dev/null); grc=$?
    if [ $grc -ne 0 ] || ! printf '%s\n' "$rraw" | grep -q '^total=[0-9]'; then echo "RIVAL_CHECK_FAILED $id rc=$grc (will retry next loop)"; continue; fi
    rivals=$(printf '%s\n' "$rraw" | grep -v '^total=' | tr '\n' ' ')
    if [ -n "$rivals" ]; then echo "HOLD_RIVAL $id rivals=[$rivals]"; touch /tmp/claude-0/repush_done/$id; continue; fi
    (
      flock 8
      cd /home/user/oma-push || exit 1
      git checkout -q --detach "refs/rp/$id" && git checkout -q -B "$br" || { echo "CHECKOUT_FAILED $id"; exit 1; }
      cmp -s proofs/$id.lean /tmp/claude-0/repush_$id.lean || { echo "CONTENT_MISMATCH $id"; git checkout -q --detach origin/main; exit 1; }
      printf '\n-- The statement statements/%s.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).\n' "$id" >> proofs/$id.lean
      git add proofs/$id.lean && git -c user.name="Cole Dexter" -c user.email="10732669+cole-dexter@users.noreply.github.com" commit -q -m "proof: $id (re-check after statement merge)" -m "Co-Authored-By: Opus 5.5 <noreply@github.com>"
      sha=$(git rev-parse HEAD)
      git -c push.negotiate=true push -q origin "$br"; rc=$?
      remote=$(git ls-remote origin "refs/heads/$br" | cut -f1)
      git checkout -q --detach origin/main
      if [ $rc -eq 0 ] && [ "$remote" = "$sha" ]; then
        echo "REPUSHED $id $br ${sha:0:10} $(awk -v i=$id '$1==i{print "REOPEN_NEEDED pr=" $2}' /tmp/claude-0/closed_prs.txt)"
      else echo "PUSH_FAILED $id rc=$rc remote=$remote local=$sha"; exit 1; fi
    ) 8>/tmp/claude-0/push.lock && touch /tmp/claude-0/repush_done/$id
  done
  sleep 300
done
