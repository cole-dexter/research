#!/bin/bash
# usage: memcheck.sh <label> <id> <file> : tools/check.sh against current main under check.lock (in worktree /tmp/claude-0/checkwt), sampling memory of lean processes
export PATH=$HOME/.elan/bin:$PATH
label=$1; id=$2; f=$3; M=/home/user/open-math-agents; W=/tmp/claude-0/checkwt; out=/tmp/claude-0/rescue/mem_$label.txt
export OMA_FC=$M/.oma/formal-conjectures
(
  flock 9
  git -C $M fetch -q --depth 1 upstream main
  cd $W && git checkout -q --detach upstream/main
  cp "$f" proofs/$id.lean
  t0=$(date +%s)
  ( while true; do a=0; r=0; for p in $(pgrep -x lean; pgrep -f 'lake env lean'); do s=$(awk '/^RssAnon/{a=$2}/^VmRSS/{r=$2}END{print a+0, r+0}' /proc/$p/status 2>/dev/null); a=$((a+${s% *})); r=$((r+${s#* })); done; echo "$a $r"; sleep 2; done ) > /tmp/claude-0/rescue/mem_$label.samples 2>/dev/null &
  sp=$!
  v=$(tools/check.sh proofs/$id.lean 2>/tmp/claude-0/rescue/mem_$label.err)
  t1=$(date +%s); kill $sp 2>/dev/null
  git checkout -q upstream/main -- proofs/$id.lean 2>/dev/null || rm -f proofs/$id.lean
  pa=$(sort -n /tmp/claude-0/rescue/mem_$label.samples | tail -1 | cut -d' ' -f1); pr=$(sort -n -k2 /tmp/claude-0/rescue/mem_$label.samples | tail -1 | cut -d' ' -f2)
  echo "MEMCHECK $label $id verdict=$(printf '%s' "$v" | python3 -I -c 'import json,sys
try: d=json.loads(sys.stdin.read()); print(d.get("verdict"),"|",str(d.get("reason",""))[:150])
except Exception as e: print("PARSE_ERROR",e)') wall=$((t1-t0))s peakRssAnon=$((pa/1024))MB peakVmRSS=$((pr/1024))MB" | tee $out
) 9>/tmp/claude-0/check.lock
