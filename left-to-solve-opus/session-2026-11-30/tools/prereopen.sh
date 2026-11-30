#!/bin/bash
# usage: prereopen.sh <id> <expected_sha10> ...pairs ; prints push confirmation, statement PR, our PR, and open PRs on the id
while [ $# -ge 2 ]; do id=$1; s=$2; shift 2
  br=$(grep "^$id:" /tmp/claude-0/pairs.txt | cut -d: -f2 | tail -1)
  r=$(git -C /home/user/oma-push ls-remote origin "refs/heads/$br" | cut -c1-10)
  pr=$(awk -v i=$id '$1==i{print $2}' /tmp/claude-0/closed_prs.txt | tail -1)
  st=$(awk -v i=$id '$1==i{print $2"("$3")"}' /tmp/claude-0/deps.tsv | tail -1)
  onmain=$(git -C /home/user/open-math-agents cat-file -e upstream/main:proofs/$id.lean 2>/dev/null && echo PROOF_ON_MAIN || echo no_proof_on_main)
  op=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title \"$id\"" --jq '[.items[]|select(.user.login!="cole-dexter")|"\(.number):\(.user.login)"]|join(",")'); rc=$?
  older=""; for x in ${op//,/ }; do n=${x%%:*}; [ -n "$pr" ] && [ "$n" -lt "$pr" ] && older="$older $x"; done
  echo "$id br=$br pr=#$pr stmt=$st remote=$r expect=$s $([ "$r" = "$s" ] && echo PUSH_OK || echo PUSH_MISMATCH) $onmain others=[$op] older=[${older# }] searchrc=$rc"
done
