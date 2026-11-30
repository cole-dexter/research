#!/bin/bash
# duplicate checks for a step id; prints TAKEN lines if any
id="$1"; cd /home/user/open-math-agents
r=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr in:title \"$id\"" --jq '.items[] | "\(.number) \(.state) \(.user.login) \(.title)"' 2>&1)
echo "$r" | awk -v id="$id" '{t=$4; if (t==id) print "PR-EXACT: "$0; }'
echo "search-count: $(echo "$r" | grep -c .)"
c=$(curl -s -o /dev/null -w '%{http_code}' "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/$id.lean"); echo "raw: $c"
curl -s "https://lefttosolve.com/api/problems/$id" | python3 -I -c 'import json,sys
try:
    d=json.load(sys.stdin); p=d.get("problem",d); print("api solved:",p.get("solved"),"status:",p.get("status"))
except Exception as e: print("api err",e)'
echo "branches: $(git ls-remote origin "refs/heads/oma/$id*" | wc -l)"
