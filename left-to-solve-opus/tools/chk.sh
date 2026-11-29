#!/bin/bash
for id in "$@"; do
r=$(curl -s -o /dev/null -w '%{http_code}' https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/$id.lean)
s=$(curl -s https://lefttosolve.com/api/problems/$id | python3 -c "import json,sys;d=json.load(sys.stdin);print(d.get('solution'))" 2>/dev/null)
p=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr in:title \"$id\"" --jq '.items[] | "\(.number):\(.state):\(.user.login):\(.title)"' | grep -F ":$id" | grep -E ":$id\$" | tr '\n' ' ')
echo "$id raw=$r sol=$s prs=[$p]"
sleep 2
done
