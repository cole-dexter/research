#!/bin/bash
# Watches the exact paths of our open PRs on upstream main (logs DUP_ON_MAIN once per path, with the merging PR from the site ledger),
# and lint/data changes on main (logs LINT_CHANGED, then re-lints our open files with the new tools/lint.py).
R=/tmp/claude-0/dupwrepo; L=/tmp/claude-0/dupwatch.log; SP=/tmp/claude-0/-home-user/5cbc3e39-a77b-5854-97f5-c20bbc8fc3e4/scratchpad
[ -d $R ] || { git init -q --bare $R; git -C $R remote add upstream https://github.com/lefttosolve2/open-math-agents; }
declare -A done; lastlint=""
while true; do
  if git -C $R fetch -q --depth 1 upstream +main:refs/remotes/upstream/main 2>>$L.err; then
    M=refs/remotes/upstream/main
    while read -r ours f; do
      [ -n "${done[$f]}" ] && continue
      if git -C $R cat-file -e $M:$f 2>/dev/null; then done[$f]=1; echo "DUP_ON_MAIN $(date -u +%FT%TZ) ours=#$ours file=$f" >> $L; fi
    done < /tmp/claude-0/wf/dupwatch_ids.txt
    cur=$(git -C $R rev-parse $M:tools/lint.py $M:data/catalog.json 2>/dev/null | tr '\n' ' ')
    if [ -n "$lastlint" ] && [ "$cur" != "$lastlint" ]; then
      bad=$( ( flock 9; M=/home/user/open-math-agents; W=/tmp/claude-0/checkwt; git -C $M fetch -q --depth 1 upstream main; cd $W && git checkout -q --detach upstream/main; while read -r ours f; do src=$SP/audit/$ours.lean; [ -f "$src" ] || continue; cp "$src" "$f"; python3 -I tools/lint.py "$f" data/catalog.json >/dev/null 2>&1 || printf ' #%s' $ours; git checkout -q upstream/main -- "$f" 2>/dev/null || rm -f "$f"; done < /tmp/claude-0/wf/dupwatch_ids.txt ) 9>/tmp/claude-0/check.lock )
      echo "LINT_CHANGED $(date -u +%FT%TZ) relint_fail=[$bad]" >> $L
    fi
    lastlint=$cur
  else echo "DUPWATCH_FETCH_ERROR $(date -u +%FT%TZ)" >> $L; fi
  sleep 120
done
