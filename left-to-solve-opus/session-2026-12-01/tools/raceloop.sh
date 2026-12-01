#!/bin/bash
# Every 5 min: run racescan; log THEIRS_ON_MAIN lines not seen before (keyed by id + main proof hash + our tip).
touch /tmp/claude-0/race_seen.txt
while true; do
  /tmp/claude-0/s/racescan.sh 2>/dev/null | grep -E '^(THEIRS_ON_MAIN|RACE_FETCH_FAILED)' | while read -r line; do
    id=$(echo "$line" | awk '{print $2}'); tip=$(echo "$line" | grep -o 'tip=[0-9a-f]*'); mh=$(git -C /home/user/open-math-agents show upstream/main:proofs/$id.lean 2>/dev/null | sha1sum | cut -c1-8)
    key="$id $mh $tip"; grep -qxF "$key" /tmp/claude-0/race_seen.txt && continue
    echo "$key" >> /tmp/claude-0/race_seen.txt; echo "$(date -u +%H:%M) RACE $line"
  done
  sleep 300
done
