import json,subprocess,time
c=json.load(open('/tmp/claude-0/rev/recent_unproved.json'))
outp='/tmp/claude-0/rev/recent_prstatus.jsonl'
done=set()
try:
    for l in open(outp): done.add(json.loads(l)['id'])
except FileNotFoundError: pass
for t,xs in c:
    if t in done: continue
    for a in range(4):
        r=subprocess.run(['gh','api','-X','GET','search/issues','-f','q=repo:lefttosolve2/open-math-agents is:pr is:open in:title "%s"'%t,'--jq','[.items[]|{n:.number,u:.user.login,c:.created_at}]'],capture_output=True,text=True)
        if r.returncode==0: break
        time.sleep(20)
    prs=json.loads(r.stdout) if r.returncode==0 else None
    open(outp,'a').write(json.dumps({'id':t,'stmt':xs,'open':prs})+'\n'); time.sleep(2.2)
print('RECENT_SCAN_DONE',flush=True)
