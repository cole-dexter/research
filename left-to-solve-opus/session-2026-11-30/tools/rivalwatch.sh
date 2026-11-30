#!/bin/bash
# watch rejected rival PRs for new activity (a pushed fix would let them merge first)
st=/tmp/claude-0/rivalwatch_state.txt; touch $st
while true; do
  for n in $(cat /tmp/claude-0/rival_prs.txt 2>/dev/null); do
    u=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr $n" --jq ".items[]|select(.number==$n)|\"\(.state) \(.updated_at)\"" 2>/dev/null)
    [ -z "$u" ] && continue
    old=$(grep "^$n " $st | cut -d' ' -f2-)
    if [ -n "$old" ] && [ "$old" != "$u" ]; then echo "$(date -u +%H:%M) RIVAL_ACTIVITY pr=$n was=[$old] now=[$u]"; fi
    grep -v "^$n " $st > $st.tmp; echo "$n $u" >> $st.tmp; mv $st.tmp $st
    sleep 3
  done
  sleep 120
done
