import json,subprocess,time,sys
cat=json.load(open('/tmp/claude-0/rev/cats.json'))
ids=cat['barker_gf']+cat['conj_formula']
outp='/tmp/claude-0/rev/prstatus.jsonl'
done=set()
try:
    for l in open(outp): done.add(json.loads(l)['id'])
except FileNotFoundError: pass
for i in ids:
    if i in done: continue
    for attempt in range(4):
        r=subprocess.run(['gh','api','-X','GET','search/issues','-f','q=repo:lefttosolve2/open-math-agents is:pr in:title "%s"'%i,'--jq','[.items[]|{n:.number,s:.state,u:.user.login,m:.pull_request.merged_at}]'],capture_output=True,text=True)
        if r.returncode==0: break
        time.sleep(20)
    try: prs=json.loads(r.stdout) if r.returncode==0 else None
    except Exception: prs=None
    open(outp,'a').write(json.dumps({'id':i,'prs':prs,'cat':'barker' if i in cat['barker_gf'] else 'formula'})+'\n')
    time.sleep(2.4)
print('PRSCAN_DONE',flush=True)
