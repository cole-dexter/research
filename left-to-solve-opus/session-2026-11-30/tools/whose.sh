#!/bin/bash
# whose.sh <id> <branch> : compare main's proof with our branch's
id=$1; br=$2
curl -s -o /tmp/claude-0/main_$id.lean https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/$id.lean
cd /home/user/oma-push && git fetch -q origin "+refs/heads/$br:refs/wh/$id" && git show "refs/wh/$id:proofs/$id.lean" > /tmp/claude-0/ours_$id.lean
cmp -s /tmp/claude-0/main_$id.lean /tmp/claude-0/ours_$id.lean && echo "$id: MAIN == OURS" || echo "$id: main differs from ours ($(wc -c < /tmp/claude-0/main_$id.lean) vs $(wc -c < /tmp/claude-0/ours_$id.lean) bytes)"
