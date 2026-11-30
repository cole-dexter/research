#!/bin/bash
# For each live, unmerged PR of ours: list other open PRs with the id; fetch each rival's proof and compare lengths.
M=/home/user/open-math-agents; P=/home/user/oma-push; mkdir -p /tmp/claude-0/expo
sort -u -k1,1 /tmp/claude-0/live_prs.txt | while read id br pr; do
  git -C $M cat-file -e upstream/main:proofs/$id.lean 2>/dev/null && continue
  riv=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title \"$id\"" --jq '[.items[]|select(.user.login!="cole-dexter")|"\(.number):\(.user.login)"]|join(" ")' 2>/dev/null)
  [ -z "$riv" ] && { echo "SAFE $id #$pr no_rival"; continue; }
  git -C $P fetch -q origin "+refs/heads/$br:refs/ex/$id" 2>/dev/null; git -C $P show refs/ex/$id:proofs/$id.lean > /tmp/claude-0/expo/ours_$id.lean 2>/dev/null
  ol=$(python3 -I $M/tools/prooflen.py /tmp/claude-0/expo/ours_$id.lean)
  out="$id #$pr ours=$ol"; worst=SAFE
  for x in $riv; do n=${x%%:*}; u=${x#*:}
    timeout 90 git -C $P fetch -q --depth 1 upstream "+refs/pull/$n/head:refs/ex/pr$n" 2>/dev/null
    if git -C $P show refs/ex/pr$n:proofs/$id.lean > /tmp/claude-0/expo/pr${n}_$id.lean 2>/dev/null; then
      rl=$(python3 -I $M/tools/prooflen.py /tmp/claude-0/expo/pr${n}_$id.lean)
      r=$(python3 -I $M/tools/prooflen.py /tmp/claude-0/expo/pr${n}_$id.lean /tmp/claude-0/expo/ours_$id.lean | cut -d' ' -f1)
      out="$out | #$n $u len=$rl ours_vs_theirs=$r"; [ "$r" != shorter ] && worst=EXPOSED
    else out="$out | #$n $u (no proofs/$id.lean: statement or other)"; fi
  done
  echo "$worst $out"
done
