#!/bin/bash
# Restart a running loop script ($1, basename) when its main process is idle in sleep; append to log $2.
name=$1; log=$2
while true; do
  pids=$(pgrep -f "/tmp/claude-0/s/$name"); [ -z "$pids" ] && { nohup /tmp/claude-0/s/$name >> $log 2>&1 & echo "SWAP2 $name started (was not running) pid=$!"; break; }
  main=$(for p in $pids; do pp=$(ps -o ppid= -p $p | tr -d ' '); pgrep -f "/tmp/claude-0/s/$name" | grep -qx "$pp" || echo $p; done | head -1)
  kids=$(pgrep -P $main | while read c; do tr '\0' ' ' < /proc/$c/cmdline; echo; done)
  if echo "$kids" | grep -q '^sleep ' && ! echo "$kids" | grep -qv '^sleep '; then
    kill $pids; sleep 1; nohup /tmp/claude-0/s/$name >> $log 2>&1 & echo "SWAP2 $name restarted pid=$! at $(date -u +%H:%M)"; break
  fi
  sleep 5
done
