#!/bin/bash
# every 5 min: classify our solved entries; print any change in cole-dexter outcomes (open / known / misstated) and maintainer 'confirmed' activity
S=/tmp/claude-0/reviewwatch_state.txt; touch $S
while true; do
  cur=$(curl -s -m 60 'https://lefttosolve.com/api/solved?limit=30000' | python3 -c '
import json,sys
d=json.load(sys.stdin)
m=sorted((x["problem_id"],x["outcome"]) for x in d["solved"] if x["handle"]=="cole-dexter" and not x["step"] and x["outcome"]!="pending")
print(";".join(a+"="+b for a,b in m))' 2>/dev/null)
  if [ -n "$cur" ] && [ "$cur" != "$(cat $S)" ]; then
    old=$(cat $S); echo "$(date -u +%H:%M) REVIEW_CHANGE added=[$(comm -13 <(echo "$old" | tr ';' '\n' | sort) <(echo "$cur" | tr ';' '\n' | sort) | tr '\n' ' ')]"
    echo "$cur" > $S
  fi
  sleep 300
done
