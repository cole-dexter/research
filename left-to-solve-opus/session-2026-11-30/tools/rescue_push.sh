#!/bin/bash
# usage: rescue_push.sh <id> <branch> <verified_file> <note>  ; appends a comment line, pushes, confirms with ls-remote
id=$1; br=$2; vf=$3; note=$4
(
  flock 8
  cd /home/user/oma-push || exit 1
  git fetch -q origin "+refs/heads/$br:refs/rp2/$id" || { echo "FETCH_FAILED $id"; exit 1; }
  git checkout -q --detach "refs/rp2/$id" && git checkout -q -B "$br" || { echo "CHECKOUT_FAILED $id"; exit 1; }
  f=proofs/$id.lean
  cmp -s "$f" "$vf" || { echo "CONTENT_MISMATCH $id"; git checkout -q --detach origin/main; exit 1; }
  printf '\n-- %s\n' "$note" >> "$f"
  git add "$f" && git -c user.name="Cole Dexter" -c user.email="10732669+cole-dexter@users.noreply.github.com" commit -q -m "proof: $id (re-check against main)" -m "Co-Authored-By: Opus 5.5 <noreply@github.com>"
  sha=$(git rev-parse HEAD); git -c push.negotiate=true push -q origin "$br"; rc=$?
  remote=$(git ls-remote origin "refs/heads/$br" | cut -f1); git checkout -q --detach origin/main
  if [ $rc -eq 0 ] && [ "$remote" = "$sha" ]; then echo "RESCUE_PUSHED $id $br ${sha:0:10}"; else echo "RESCUE_PUSH_FAILED $id rc=$rc remote=$remote local=$sha"; exit 1; fi
) 8>/tmp/claude-0/push.lock
