#!/bin/bash
# Every 10 min: our PRs carrying the merger's filed-early label (rejected for good and closed; invisible in open-rejections).
L=/tmp/claude-0/filedearly.log; K=/tmp/claude-0/filedearly_known.txt; touch $K
while true; do
  out=$(gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr author:cole-dexter label:filed-early' -f per_page=100 --jq '.items[] | "\(.number) \(.title)"' 2>&1)
  if [ $? -ne 0 ] || printf '%s' "$out" | grep -q '"message"'; then echo "FE_FETCH_ERROR $(date -u +%FT%TZ) $(printf '%s' "$out" | head -c 120)" >> $L
  else printf '%s\n' "$out" | while read -r n t; do [ -z "$n" ] && continue; grep -qx "$n" $K || { echo "$n" >> $K; echo "FILED_EARLY_REJECTION $(date -u +%FT%TZ) pr=$n id=$t" >> $L; }; done; fi
  sleep 600
done
