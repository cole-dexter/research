#!/bin/bash
# usage: rescue_check.sh <label> <id> <file>   ; checks <file> as proofs/<id>.lean against current main under check.lock,
# in the dedicated worktree /tmp/claude-0/checkwt (so the main checkout never holds a foreign proof file)
export PATH=$HOME/.elan/bin:$PATH
label=$1; id=$2; f=$3; M=/home/user/open-math-agents; W=/tmp/claude-0/checkwt
export OMA_FC=$M/.oma/formal-conjectures
v=$( ( flock 9; git -C $M fetch -q --depth 1 upstream main; cd $W && git checkout -q --detach upstream/main && cp "$f" proofs/$id.lean && tools/check.sh proofs/$id.lean; cd $W && (git checkout -q upstream/main -- proofs/$id.lean 2>/dev/null || rm -f proofs/$id.lean) ) 9>/tmp/claude-0/check.lock 2>/tmp/claude-0/rescue/$label.err)
echo "$v" > /tmp/claude-0/rescue/$label.json
echo "RESCUE_CHECK $label $id verdict=$(printf '%s' "$v" | python3 -I -c 'import json,sys
try:
  d=json.loads(sys.stdin.read()); print(d.get("verdict"), "|", str(d.get("reason",""))[:200])
except Exception as e: print("PARSE_ERROR", e)')"
