#!/bin/bash
# usage: verify_ready.sh <id> <branch> [expected_sha] : hygiene + measured check vs main + rival check, for a lane's PROOF/DISPROOF-READY
id=$1; br=$2; exp=$3; P=/home/user/oma-push; M=/home/user/open-math-agents; R=/tmp/claude-0/rescue
git -C $P fetch -q origin "+refs/heads/$br:refs/vr/$id" || { echo "VERIFY $id FETCH_FAILED $br"; exit 1; }
sha=$(git -C $P rev-parse --short=10 refs/vr/$id); [ -n "$exp" ] && [ "${sha:0:${#exp}}" != "$exp" ] && echo "VERIFY $id SHA_MISMATCH got=$sha expected=$exp"
files=$(git -C $P diff --name-only $(git -C $P merge-base refs/vr/$id origin/main 2>/dev/null || echo origin/main) refs/vr/$id 2>/dev/null | tr '\n' ' ')
git -C $P show refs/vr/$id:proofs/$id.lean > $R/vr_$id.lean || { echo "VERIFY $id NO_FILE proofs/$id.lean"; exit 1; }
f=$R/vr_$id.lean; bytes=$(wc -c < $f); q=$(grep -c '"' $f); bad=$(grep -c -E '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b' $f)
au=$(git -C $P log -1 --format='%an <%ae>' refs/vr/$id); tr=$(git -C $P log -1 --format=%B refs/vr/$id | grep -c 'Co-Authored-By: Opus 5.5 <noreply@github.com>')
onmain=$(git -C $M cat-file -e upstream/main:proofs/$id.lean 2>/dev/null && echo PROOF_ON_MAIN || echo no_proof_on_main)
riv=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title \"$id\"" --jq '[.items[]|select(.user.login!="cole-dexter")|"\(.number):\(.user.login)"]|join(",")' 2>/dev/null)
echo "VERIFY $id sha=$sha bytes=$bytes quotes=$q badtokens=$bad author=[$au] trailer=$tr files=[$files] $onmain rivals=[$riv]"
/tmp/claude-0/s/memcheck.sh vr_$id $id $f
# --- rival proof audit (added 03:25 UTC): classify each open rival by its diff, and check any proof rival
for rv in $(echo "$riv" | tr ',' ' '); do
  n=${rv%%:*}; [ -z "$n" ] && continue
  if git -C /tmp/claude-0/rivrepo fetch -q --depth 2 upstream pull/$n/head:refs/tmp/va$n 2>/dev/null; then
    if git -C /tmp/claude-0/rivrepo cat-file -e refs/tmp/va$n:proofs/$id.lean 2>/dev/null; then
      git -C /tmp/claude-0/rivrepo show refs/tmp/va$n:proofs/$id.lean > $R/va_$n.lean
      ours=$(python3 $M/tools/prooflen.py $f 2>/dev/null); theirs=$(python3 $M/tools/prooflen.py $R/va_$n.lean 2>/dev/null)
      echo "RIVAL_PROOF $id pr=$n prooflen ours=$ours theirs=$theirs"
      bash /tmp/claude-0/s/rescue_check.sh rival_va$n $id $R/va_$n.lean | sed "s/^/RIVAL_VERDICT pr=$n /"
    else
      echo "RIVAL_NOT_PROOF $id pr=$n"
    fi
  else
    echo "RIVAL_FETCH_FAILED $id pr=$n"
  fi
done
