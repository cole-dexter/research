#!/bin/bash
# every 60 s (lock-free, own bare repo): for each id in pre_ready.txt (id sha stmtPR), report when statements/<id>.lean lands on upstream main
R=/tmp/claude-0/pwrepo; L=/tmp/claude-0/wf/pre_ready.txt; done_f=/tmp/claude-0/wf/pre_merged.txt; touch $done_f
while true; do
  git -C $R fetch -q --depth 1 upstream +main:refs/remotes/upstream/main 2>/dev/null
  while read -r id sha spr; do
    [ -z "$id" ] && continue
    grep -qx "$id" $done_f && continue
    if git -C $R cat-file -e upstream/main:statements/$id.lean 2>/dev/null; then
      if git -C $R cat-file -e upstream/main:proofs/$id.lean 2>/dev/null; then echo "$(date -u +%H:%M) PRE_LOST $id proof_already_on_main"; else echo "$(date -u +%H:%M) PRE_MERGED $id sha=$sha stmtpr=$spr main=$(git -C $R rev-parse --short upstream/main)"; fi
      echo $id >> $done_f
    fi
  done < $L
  sleep 60
done
