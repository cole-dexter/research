#!/bin/bash
# Every 3 min: read the complete open-rejections view for cole-dexter; print any PR not seen before.
# If the site returns an error object (e.g. submission_list_unavailable), report it once per outage and once on recovery.
K=/tmp/claude-0/rej_known.txt; touch $K; S=/tmp/claude-0/rejwatch_site_state; echo ok > $S
while true; do
  out=$(curl -s -m 40 'https://lefttosolve.com/api/pending?handle=cole-dexter&view=open-rejections')
  st=$(printf '%s' "$out" | python3 -I -c 'import json,sys
try:
  d=json.load(sys.stdin); print("ok" if "submissions" in d else "siteerr:"+str(d.get("error","?")))
except Exception: print("fetcherr")' 2>/dev/null)
  prev=$(cat $S)
  if [ "$st" = ok ]; then
    [ "$prev" != ok ] && echo "REJWATCH_SITE_RECOVERED $(date -u +%H:%M)"
    printf '%s' "$out" | python3 -I -c '
import json,sys
d=json.load(sys.stdin); known=set(open(sys.argv[1]).read().split())
for x in d["submissions"]:
    if str(x["pr"]) not in known:
        print("NEW_REJECTION", x["id"], "pr=%s" % x["pr"], "reason=%s" % x.get("reason",""), flush=True)
        open(sys.argv[1],"a").write(str(x["pr"])+"\n")
' $K
  elif [ "$st" != "$prev" ]; then echo "REJWATCH_FETCH_ERROR $(date -u +%H:%M) $st"; fi
  echo "$st" > $S
  sleep 180
done
