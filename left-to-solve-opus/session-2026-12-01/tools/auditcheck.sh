#!/bin/bash
# usage: auditcheck.sh <label> <relpath> <srcfile> : tools/check.sh <relpath> against current main in /tmp/claude-0/checkwt under check.lock, with wall time and peak memory
export PATH=$HOME/.elan/bin:$PATH
label=$1; rel=$2; f=$3; M=/home/user/open-math-agents; W=/tmp/claude-0/checkwt
export OMA_FC=$M/.oma/formal-conjectures
(
  flock 9
  git -C $M fetch -q --depth 1 upstream main
  cd $W && git checkout -q --detach upstream/main
  cp "$f" "$rel"
  t0=$(date +%s)
  ( while true; do a=0; for p in $(pgrep -x lean); do s=$(awk '/^RssAnon/{print $2}' /proc/$p/status 2>/dev/null); a=$((a+${s:-0})); done; echo "$a"; sleep 2; done ) > /tmp/claude-0/rescue/audit_$label.samples 2>/dev/null &
  sp=$!
  v=$(tools/check.sh "$rel" 2>/tmp/claude-0/rescue/audit_$label.err)
  t1=$(date +%s); kill $sp 2>/dev/null
  git checkout -q upstream/main -- "$rel" 2>/dev/null || rm -f "$rel"
  printf '%s' "$v" > /tmp/claude-0/rescue/audit_$label.json
  pa=$(sort -n /tmp/claude-0/rescue/audit_$label.samples | tail -1)
  echo "AUDITCHECK $label $rel verdict=$(printf '%s' "$v" | python3 -I -c 'import json,sys
try: d=json.loads(sys.stdin.read()); print(d.get("verdict"),"|",str(d.get("reason",""))[:200])
except Exception as e: print("PARSE_ERROR",e)') wall=$((t1-t0))s peakRssAnon=$((${pa:-0}/1024))MB"
) 9>/tmp/claude-0/check.lock
