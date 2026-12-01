#!/bin/bash
# Every 60s, under check.lock, restore tracked files that a check loop's "rm -f proofs/<id>.lean" removed after the
# proof had merged to main (the loops copy a proof in, check it, then delete it).
M=/home/user/open-math-agents
while true; do
  ( flock 9; cd $M || exit 0; D=$(git status --porcelain | awk '$1=="D"{print $2}'); [ -n "$D" ] && git checkout -q upstream/main -- $D 2>/dev/null && echo "$(date -u +%H:%M) RESTORED $(echo $D | wc -w): $D" ) 9>/tmp/claude-0/check.lock
  sleep 60
done
