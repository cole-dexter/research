#!/bin/bash
# usage: fresh_rivalcheck.sh <id> : for a freshly merged statement that has open rival PRs, check every rival whose
# head tree has proofs/<id>.lean (oldest first, verdict only, never read). Prints FRESH_TAKEN or FRESH_RIVALFAIL.
id=$1; M=/home/user/open-math-agents; mkdir -p /tmp/claude-0/rivalfiles
prs=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title \"$id\"" --jq ".items[]|select(.user.login!=\"cole-dexter\")|select(.title|test(\"\\\\.R[0-9]\")|not)|.number" 2>/dev/null | sort -n)
res=""
for n in $prs; do
  ok=0; for t in 1 2 3 4; do git -C /tmp/claude-0/rivrepo fetch -q --depth 2 upstream pull/$n/head:refs/tmp/fr$n 2>/dev/null && { ok=1; break; }; sleep $((t*5)); done
  [ $ok = 1 ] || { res="$res #$n:fetchfail"; continue; }
  if ! git -C /tmp/claude-0/rivrepo cat-file -e refs/tmp/fr$n:proofs/$id.lean 2>/dev/null; then res="$res #$n:noproof"; continue; fi
  git -C /tmp/claude-0/rivrepo show refs/tmp/fr$n:proofs/$id.lean > /tmp/claude-0/rivalfiles/fr_${id}_$n.lean
  v=$(/tmp/claude-0/s/rescue_check.sh fr_${id}_$n $id /tmp/claude-0/rivalfiles/fr_${id}_$n.lean | sed 's/.*verdict=//')
  res="$res #$n:${v%% *}"
  case "$v" in accepted*) echo "$(date -u +%H:%M) FRESH_TAKEN $id #$n accepted [$res ]"; exit 0;; esac
done
echo "$(date -u +%H:%M) FRESH_RIVALFAIL $id rivals=[$res ]"
