#!/bin/bash
# every 45 s (lock-free fetch in its own bare repo): when statements/<id>.lean of a queued id (pre_ready.txt: id sha stmtPR)
# lands on upstream main, log PRE_MERGED, then at once compare the merged statement with the prepared one, list open rivals,
# and run memcheck on the queued proof against main; log PRE_VERIFIED with all of it.
R=/tmp/claude-0/pwrepo; L=/tmp/claude-0/wf/pre_ready.txt; done_f=/tmp/claude-0/wf/pre_merged.txt; touch $done_f
while true; do
  git -C $R fetch -q --depth 1 upstream +main:refs/remotes/upstream/main 2>/dev/null
  while read -r id sha spr; do
    [ -z "$id" ] && continue
    grep -qx "$id" $done_f && continue
    if git -C $R cat-file -e upstream/main:statements/$id.lean 2>/dev/null; then
      echo $id >> $done_f
      if git -C $R cat-file -e upstream/main:proofs/$id.lean 2>/dev/null; then echo "$(date -u +%H:%M:%S) PRE_LOST $id proof_already_on_main"; continue; fi
      echo "$(date -u +%H:%M:%S) PRE_MERGED $id sha=$sha stmtpr=$spr"
      short=${id#oeis-}; ref=/tmp/claude-0/wf/prerev/${short}_$spr.lean
      if git -C $R show upstream/main:statements/$id.lean | cmp -s - $ref; then st=match; else st=DIFFERS; fi
      git -C $R fetch -q origin "+$sha" 2>/dev/null || git -C $R fetch -q https://github.com/cole-dexter/open-math-agents "oma/$id" 2>/dev/null
      f=/tmp/claude-0/rescue/pre_$id.lean; git -C $R show $sha:proofs/$id.lean > $f 2>/dev/null || git -C $R show FETCH_HEAD:proofs/$id.lean > $f
      riv=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title \"$id\"" --jq '[.items[]|select(.user.login!="cole-dexter")|"\(.number):\(.user.login)"]|join(",")' 2>/dev/null)
      mc=$(/tmp/claude-0/s/memcheck.sh pre_$id $id $f | tail -1)
      echo "$(date -u +%H:%M:%S) PRE_VERIFIED $id stmt=$st rivals=[$riv] $mc"
    fi
  done < $L
  sleep 45
done
