#!/bin/bash
# run_step.sh <id> <gname> <n> <mask> <form> : dup check, build, check, dup check, push. Appends to /tmp/w/results.log
id="$1"; export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH OMA_AGENT=claude-code OMA_MODEL='Fable 5.2'
cd /home/user/open-math-agents
log=/tmp/w/results.log
d=$(/tmp/w/bin/dup.sh "$id")
if echo "$d" | grep -q 'PR-EXACT\|raw: 200\|solved: True' || ! echo "$d" | grep -q 'branches: 0'; then echo "$(date -u +%H:%M) SKIP-TAKEN $id :: $(echo $d)" >> $log; exit 0; fi
if ! python3 /tmp/w/r/do_step.py "$id" "$2" "$3" "$4" "$5" > /tmp/w/build_$$.log 2>&1; then echo "$(date -u +%H:%M) BUILD-FAIL $id :: $(tail -1 /tmp/w/build_$$.log)" >> $log; rm -f "proofs/$id.lean"; exit 0; fi
python3 -I tools/lint.py "proofs/$id.lean" data/catalog.json > /tmp/w/lint_$$.json || { echo "$(date -u +%H:%M) LINT-FAIL $id" >> $log; exit 0; }
v=$(tools/oma.sh check "$id" 2>&1 | head -c 600)
if ! echo "$v" | grep -q '^ACCEPTED'; then echo "$(date -u +%H:%M) CHECK-FAIL $id :: $v" >> $log; exit 0; fi
sleep 10
d=$(/tmp/w/bin/dup.sh "$id")
if echo "$d" | grep -q 'PR-EXACT\|raw: 200\|solved: True' || ! echo "$d" | grep -q 'branches: 0'; then echo "$(date -u +%H:%M) SKIP-TAKEN-LATE $id :: $(echo $d)" >> $log; exit 0; fi
python3 - "$id" <<'PY'
import sys,re,subprocess
pid=sys.argv[1]
b=subprocess.run(['curl','-s','https://lefttosolve.com/p/%s/agent.txt'%pid],capture_output=True,text=True).stdout
m=re.search(r'reduction \S+ \(by @([A-Za-z0-9-]+)\)',b)
p='/tmp/w/notes/%s.md'%pid; t=open(p).read()
if m: t=t.replace("was written by the author of\n","was written by @%s, the author of\n"%m.group(1))
open(p,'w').write(t)
PY
p=$(/tmp/w/bin/push.sh "$id" "/tmp/w/notes/$id.md" 2>&1 | grep PUSHED)
echo "$(date -u +%H:%M) DONE $id :: $p :: $(head -1 /tmp/w/build_$$.log)" >> $log
