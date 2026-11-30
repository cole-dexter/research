#!/bin/bash
# For each live PR: if main has proofs/<id>.lean, decide whether it is ours (merged) or someone else's, and if theirs
# whether our branch tip is shorter (rescue by re-check push) or not (withdraw before the merger rejects it).
M=/home/user/open-math-agents; P=/home/user/oma-push
sort -u -k1,1 /tmp/claude-0/live_prs.txt | while read id br pr; do
  git -C $M cat-file -e upstream/main:proofs/$id.lean 2>/dev/null || continue
  git -C $P fetch -q origin "+refs/heads/$br:refs/rs/$id" 2>/dev/null || { echo "RACE_FETCH_FAILED $id $br"; continue; }
  mh=$(git -C $M show upstream/main:proofs/$id.lean | sha1sum | cut -c1-12)
  mine=0; for r in refs/rs/$id refs/rs/$id^ refs/rs/$id~2; do h=$(git -C $P show $r:proofs/$id.lean 2>/dev/null | sha1sum | cut -c1-12); [ "$h" = "$mh" ] && mine=1; done
  merged=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:merged in:title \"$id\"" --jq '[.items[]|"\(.number):\(.user.login)"]|join(",")' 2>/dev/null)
  if [ $mine = 1 ]; then echo "OURS_MERGED $id pr=$pr merged=[$merged]"; continue; fi
  git -C $M show upstream/main:proofs/$id.lean > /tmp/claude-0/race_main_$id.lean; git -C $P show refs/rs/$id:proofs/$id.lean > /tmp/claude-0/race_ours_$id.lean
  res=$(python3 -I $M/tools/prooflen.py /tmp/claude-0/race_main_$id.lean /tmp/claude-0/race_ours_$id.lean)
  echo "THEIRS_ON_MAIN $id pr=$pr merged=[$merged] prooflen=[$res] tip=$(git -C $P rev-parse --short=10 refs/rs/$id)"
done
