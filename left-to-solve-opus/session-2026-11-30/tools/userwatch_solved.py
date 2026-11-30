import json,sys
d=json.load(sys.stdin)
ids=("oeis-a378980","oeis-a339054","oeis-a339053")
m={x["problem_id"]:x for x in d["solved"] if x["problem_id"] in ids}
parts=[]
for k in ids:
    parts.append(k+"="+(str(m[k]["outcome"])+"/"+str(m[k]["points"]) if k in m else "absent"))
o=[x["problem_id"] for x in d["solved"] if x["handle"]=="cole-dexter" and x["outcome"]=="open"]
print(" ".join(parts)+" OPEN_OUTCOMES="+(",".join(o) if o else "none"))
