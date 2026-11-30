#!/bin/bash
# verify.sh <id> <statementPR> <branch> : availability, file hygiene, checker against the PR's statement
id=$1; n=$2; br=$3; export PATH=$HOME/.elan/bin:$PATH
bash /tmp/claude-0/chk.sh $id
cd /home/user/oma-push && git fetch -q origin "+refs/heads/$br:refs/vf/$id" && git show "refs/vf/$id" --stat --format="%an <%ae> %s" | cat
git show "refs/vf/$id:proofs/$id.lean" > /tmp/claude-0/v_$id.lean
echo "dquotes=$(grep -c '"' /tmp/claude-0/v_$id.lean) bad=$(grep -c -E '\bsorry\b|\badmit\b|native_decide|^axiom' /tmp/claude-0/v_$id.lean) bytes=$(wc -c < /tmp/claude-0/v_$id.lean) import=$(head -1 /tmp/claude-0/v_$id.lean)"
cd /tmp/claude-0/sprepo9 && git fetch -q --depth 2 upstream +refs/pull/$n/head:refs/sp/$n && echo "stmt files: $(git diff --name-only refs/sp/$n~1 refs/sp/$n | tr '\n' ' ')" && git show refs/sp/$n:statements/$id.lean > /tmp/claude-0/v_stmt_$id.lean
ms=$(curl -s -o /tmp/claude-0/main_stmt_$id.lean -w '%{http_code}' https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/$id.lean)
if [ "$ms" = "200" ]; then if diff -q <(sed -n '/^namespace/,$p' /tmp/claude-0/main_stmt_$id.lean) <(sed -n '/^namespace/,$p' /tmp/claude-0/v_stmt_$id.lean) >/dev/null; then echo "MAIN_STMT same as PR statement"; else echo "WARNING MAIN_STMT DIFFERS from PR statement: re-check against main before filing"; fi; else echo "MAIN_STMT none"; fi
python3 -c "
import json;rows=json.load(open('/home/user/open-math-agents/data/extra2.json'))['rows'];c=json.load(open('/home/user/open-math-agents/data/catalog.json'))
print('catalogued', any(r[0]=='$id' for r in rows) or any(p['id']=='$id' for p in c['problems']))"
cd /home/user/open-math-agents && ( flock 9; cp /tmp/claude-0/v_stmt_$id.lean statements/$id.lean; cp /tmp/claude-0/v_$id.lean proofs/$id.lean; timeout 1700 tools/check.sh proofs/$id.lean > /tmp/claude-0/v_$id.json 2>&1; rm -f statements/$id.lean proofs/$id.lean ) 9>/tmp/claude-0/check.lock
python3 -c "import json;d=json.load(open('/tmp/claude-0/v_$id.json'));print('VERDICT',d['verdict'],d['polarity'],d['reason'])"
bash /tmp/claude-0/chk.sh $id
