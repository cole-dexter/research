#!/bin/bash
# Wait until every repush3 process is idle in its 300s sleep, then replace it with repush4.
while true; do
  pids=$(pgrep -f '/tmp/claude-0/s/repush3.sh')
  [ -z "$pids" ] && { echo "SWAP: repush3 not running"; break; }
  busy=0
  for p in $pids; do
    for c in $(pgrep -P $p); do
      cmd=$(tr '\0' ' ' < /proc/$c/cmdline 2>/dev/null)
      case "$cmd" in "sleep 300"*) ;; *) case "$cmd" in *repush3.sh*) ;; *) busy=1;; esac;; esac
    done
  done
  if [ $busy -eq 0 ] && pgrep -P "$(echo $pids | tr ' ' ',')" -f '^sleep 300' >/dev/null; then
    kill $pids; sleep 1; pkill -f '^sleep 300$' -P "$(echo $pids | tr ' ' ',')" 2>/dev/null
    nohup /tmp/claude-0/s/repush4.sh >> /tmp/claude-0/repush.log 2>&1 &
    echo "SWAP: repush3 stopped while sleeping; repush4 started pid=$! at $(date -u +%H:%M)"
    break
  fi
  sleep 5
done
