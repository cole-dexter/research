#!/bin/bash
# every 15 min: statements newly on upstream main without proof and without a direct rival PR -> FRESH_FREE
R=/home/user/open-math-agents; seen=/tmp/claude-0/fresh_seen.txt
[ -f $seen ] || git -C $R ls-tree --name-only upstream/main statements/ | sed 's#statements/##; s#\.lean$##' | sort > $seen
while true; do
  ( flock 9; git -C $R fetch -q --depth 1 upstream main ) 9>/tmp/claude-0/check.lock 2>/dev/null
  git -C $R ls-tree --name-only upstream/main statements/ | sed 's#statements/##; s#\.lean$##' | sort > /tmp/claude-0/fresh_now.txt
  for id in $(comm -13 $seen /tmp/claude-0/fresh_now.txt); do
    git -C $R cat-file -e upstream/main:proofs/$id.lean 2>/dev/null && continue
    r=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title \"$id\"" --jq "[.items[]|select(.user.login!=\"cole-dexter\")|.title]|map(select(test(\"\\\\.R[0-9]\")|not))|length" 2>/dev/null)
    if [ "$r" = "0" ]; then echo "$(date -u +%H:%M) FRESH_FREE $id"; elif [ -n "$r" ]; then /tmp/claude-0/s/fresh_rivalcheck.sh $id >> /tmp/claude-0/freshwatch.log 2>&1 & fi
    sleep 2.2
  done
  cp /tmp/claude-0/fresh_now.txt $seen
  sleep 300
done
