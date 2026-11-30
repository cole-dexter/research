#!/bin/bash
# push2.sh <id> <repo-path> <notes-file> : branch oma/<slug(id)> with the single file <repo-path>; fable-notes/<slug> with notes/<id>.md
set -e
id="$1"; path="$2"; notes="$3"; cd /home/user/open-math-agents
slug=$(printf '%s' "$id" | sed 's/[^A-Za-z0-9._-]/-/g' | cut -c1-80)
BR="oma/$slug"; NB="fable-notes/$slug"
git fetch -q --depth 1 origin main
base=$(git rev-parse origin/main)
mk() {
  local idx=$(mktemp -u /tmp/w/idx.XXXXXX)
  GIT_INDEX_FILE=$idx git read-tree $base
  local blob=$(git hash-object -w "$2")
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo 100644,$blob,"$1"
  local tree=$(GIT_INDEX_FILE=$idx git write-tree); rm -f $idx
  printf '%s\n\nCo-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>\nClaude-Session: https://claude.ai/code/session_01DpPJSjdjvd9SMXo73qkEdp\n' "$3" | git commit-tree $tree -p $base
}
case "$path" in reductions/*) msg="reduction: $id";; *) msg="proof: $id";; esac
c1=$(mk "$path" "$path" "$msg")
c2=$(mk "notes/$id.md" "$notes" "notes: $id")
for i in 1 2 3 4; do git -c push.negotiate=true push -q origin "$c1:refs/heads/$BR" --force-with-lease && break || sleep $((2**i)); done
for i in 1 2 3 4; do git -c push.negotiate=true push -q origin "$c2:refs/heads/$NB" --force-with-lease && break || sleep $((2**i)); done
echo "PUSHED $BR $c1 ; $NB $c2"
