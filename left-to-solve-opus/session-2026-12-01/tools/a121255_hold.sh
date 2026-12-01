#!/bin/bash
# every 10 min: report if rival #140331 closes while no proof of oeis-a121255 is on main (then our oma/oeis-a121255 d4541969 may be filed)
while true; do
  st=$(gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr in:title "oeis-a121255"' --jq '.items[]|select(.number==140331)|.state' 2>/dev/null)
  git -C /tmp/claude-0/pwrepo fetch -q --depth 1 upstream +main:refs/remotes/upstream/main 2>/dev/null
  onmain=$(git -C /tmp/claude-0/pwrepo cat-file -e upstream/main:proofs/oeis-a121255.lean 2>/dev/null && echo yes || echo no)
  if [ "$onmain" = yes ]; then echo "$(date -u +%H:%M) A121255_PROOF_ON_MAIN (rival won; hold closed)"; exit 0; fi
  if [ "$st" = closed ]; then echo "$(date -u +%H:%M) A121255_RIVAL_CLOSED no proof on main: our d4541969 can be filed"; exit 0; fi
  sleep 600
done
