#!/bin/bash
# Every 3 min: read the complete open-rejections view for cole-dexter; print any PR not seen before.
K=/tmp/claude-0/rej_known.txt; touch $K
while true; do
  out=$(curl -s -m 40 'https://lefttosolve.com/api/pending?handle=cole-dexter&view=open-rejections')
  if printf '%s' "$out" | python3 -I -c 'import json,sys; json.load(sys.stdin)' 2>/dev/null; then
    printf '%s' "$out" | python3 -I -c '
import json,sys
d=json.load(sys.stdin); known=set(open(sys.argv[1]).read().split())
for x in d["submissions"]:
    if str(x["pr"]) not in known:
        print("NEW_REJECTION", x["id"], "pr=%s" % x["pr"], "reason=%s" % x.get("reason",""), flush=True)
        open(sys.argv[1],"a").write(str(x["pr"])+"\n")
' $K
  else echo "REJWATCH_FETCH_ERROR $(date -u +%H:%M)"; fi
  sleep 180
done
