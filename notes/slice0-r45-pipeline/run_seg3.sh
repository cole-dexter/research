#!/bin/bash
# run_seg3.sh <pid> <builder.py|SKIP> <args...> : build (unless SKIP), then check reduction + steps one Lean at a time (flock), retry on OOM, push
id="$1"; export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH OMA_AGENT=claude-code OMA_MODEL='Fable 5.2' OMA_FC=/home/user/open-math-agents/.oma/formal-conjectures
cd /home/user/open-math-agents
log=/tmp/w/results.log; V=/tmp/w/v_seg_$$.json
d=$(/tmp/w/bin/dup.sh "$id")
if echo "$d" | grep -q 'PR-EXACT\|raw: 200\|solved: True' || ! echo "$d" | grep -q 'branches: 0'; then echo "$(date -u +%H:%M) SKIP-TAKEN $id :: $(echo $d)" >> $log; exit 0; fi
B="$2"; shift 2
if [ "$B" != "SKIP" ]; then
  if ls reductions/ | grep -q "^$id\.R[0-9]*\.lean$"; then echo "$(date -u +%H:%M) SEG-SKIP has reductions $id" >> $log; exit 0; fi
  if ! python3 /tmp/w/r/$B "$id" "$@" > /tmp/w/seg_$$.log 2>&1; then echo "$(date -u +%H:%M) SEG-BUILD-FAIL $id :: $(tail -1 /tmp/w/seg_$$.log)" >> $log; rm -f "reductions/$id.R1.lean" proofs/$id.R1.H*.lean; exit 0; fi
fi
nh=$(ls proofs/ | grep -c "^$id\.R1\.H[0-9]\.lean$")
chk() {
  python3 -I tools/lint.py "$1" data/catalog.json > /dev/null || { echo LINTFAIL; return; }
  for attempt in 1 2 3; do
    rm -f $V
    flock /tmp/w/lean.lock tools/check.sh "$1" $V > /dev/null 2>&1
    r=$(python3 -I -c 'import json;d=json.load(open("'$V'"));print(d["verdict"],d["reason"][:200],"LOGLEN",len(d.get("log","")))' 2>/dev/null)
    case "$r" in accepted*) echo "$r"; return;; *"does not compile LOGLEN 0"*) sleep 5;; *) echo "$r"; return;; esac
  done
  echo "$r"
}
r=$(chk "reductions/$id.R1.lean")
if ! echo "$r" | grep -q '^accepted'; then echo "$(date -u +%H:%M) SEG-RED-FAIL $id :: $r" >> $log; exit 0; fi
for k in $(seq 1 $nh); do
  r=$(chk "proofs/$id.R1.H$k.lean")
  if ! echo "$r" | grep -q '^accepted'; then echo "$(date -u +%H:%M) SEG-STEP-FAIL $id H$k :: $r" >> $log; exit 0; fi
done
d=$(/tmp/w/bin/dup.sh "$id")
if echo "$d" | grep -q 'PR-EXACT\|raw: 200\|solved: True' || ! echo "$d" | grep -q 'branches: 0'; then echo "$(date -u +%H:%M) SKIP-TAKEN-LATE $id :: $(echo $d)" >> $log; exit 0; fi
p=$(/tmp/w/bin/push2.sh "$id.R1" "reductions/$id.R1.lean" "/tmp/w/notes/$id.R1.md" 2>&1 | grep PUSHED)
echo "$(date -u +%H:%M) SEG-DONE-RED $id.R1 :: $p" >> $log
for k in $(seq 1 $nh); do
  p=$(/tmp/w/bin/push2.sh "$id.R1.H$k" "proofs/$id.R1.H$k.lean" "/tmp/w/notes/$id.R1.H$k.md" 2>&1 | grep PUSHED)
  echo "$(date -u +%H:%M) SEG-DONE-STEP $id.R1.H$k :: $p" >> $log
done
