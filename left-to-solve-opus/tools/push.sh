#!/bin/bash
# usage: push.sh <id>   commits /home/user/open-math-agents/proofs/<id>.lean on branch oma/<id> (from fork main) and pushes to the fork
set -e
ID="$1"; SRC=/home/user/open-math-agents/proofs/$ID.lean
[ -f "$SRC" ] || { echo "no $SRC"; exit 1; }
exec 8>/tmp/claude-0/push.lock; flock 8
cd /home/user/oma-push
git config user.name "Cole Dexter"; git config user.email "10732669+cole-dexter@users.noreply.github.com"
BR="oma/$ID"
git checkout -q --detach origin/main
git checkout -q -B "$BR"
mkdir -p proofs; cp "$SRC" "proofs/$ID.lean"
git add "proofs/$ID.lean"
git commit -q -m "proof: $ID" -m "Co-Authored-By: Opus 5.5 <noreply@github.com>"
for t in 1 2 3 4; do
  if git -c push.negotiate=true push -u origin "$BR" --force-with-lease 2>&1 | tail -3; then break; fi; sleep $((t*5))
done
git ls-remote origin "refs/heads/$BR"
git checkout -q --detach origin/main
