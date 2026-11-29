#!/bin/bash
# unsolved check: raw upstream proof file, site solution, and ALL PRs whose title contains the id
# (titles like 'Prove <id>' / 'Disprove <id>' are real competing claims and get merged)
for id in "$@"; do
r=$(curl -s -o /dev/null -w '%{http_code}' https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/$id.lean)
s=$(curl -s https://lefttosolve.com/api/problems/$id | python3 -c "import json,sys;d=json.load(sys.stdin);print(d.get('solution'))" 2>/dev/null)
p=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr in:title \"$id\"" --jq '.items[] | "\(.number):\(.state):\(.user.login):\(.title)"' | python3 -c "
import sys,re
id=sys.argv[1]
for l in sys.stdin:
    t=l.rstrip('\n').split(':',3)[-1]
    if re.search(r'(^|[^A-Za-z0-9.-])'+re.escape(id)+r'($|[^A-Za-z0-9.-])', t): print(l.strip())
" "$id" | tr '\n' ' ')
taken=$(echo "$p" | tr ' ' '\n' | awk -F: '$2=="open" && $3!="cole-dexter"' | head -1)
echo "$id raw=$r sol=$s prs=[$p] $( [ -n "$taken" ] && echo TAKEN_BY_OPEN_PR )"
sleep 2
done
