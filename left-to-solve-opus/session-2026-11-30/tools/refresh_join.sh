#!/bin/bash
# stop scanner A once it reaches 19:00 (scanner B covers 19:00 onward); exit when both are done
while true; do
  if pgrep -f 'openpr_refresh.py' >/dev/null && tail -1 /tmp/claude-0/openpr_refresh2.log | grep -qE '^2026-11-29 (19|2[0-3]):|^2026-11-30'; then pkill -f '/tmp/claude-0/s/openpr_refresh.py'; echo "A stopped at $(tail -1 /tmp/claude-0/openpr_refresh2.log)"; fi
  a=0; pgrep -f '/tmp/claude-0/s/openpr_refresh.py' >/dev/null && a=1
  b=0; pgrep -f 'openpr_refresh_b.py' >/dev/null && b=1
  [ $a -eq 0 ] && [ $b -eq 0 ] && { echo "BOTH_DONE A=$(tail -1 /tmp/claude-0/openpr_refresh2.log) B=$(tail -1 /tmp/claude-0/openpr_refresh_b.log)"; break; }
  sleep 20
done
