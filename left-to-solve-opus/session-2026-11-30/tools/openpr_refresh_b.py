import subprocess,json,time,datetime,sys
# fetch all OPEN PRs (number, login, created, title) by created-time slices of <=1000 results
out=open("/tmp/claude-0/openprs_now2.tsv","a")
import os
start=datetime.datetime.fromisoformat(os.environ.get("START","2026-11-20T00:00:00")); end=datetime.datetime(2026,11,30,6)
def q(a,b,page):
    qs=f"repo:lefttosolve2/open-math-agents is:pr is:open created:{a:%Y-%m-%dT%H:%M:%SZ}..{b:%Y-%m-%dT%H:%M:%SZ}"
    for att in range(6):
        r=subprocess.run(['gh','api','-X','GET','search/issues','-f',f'q={qs}','-f','per_page=100','-f',f'page={page}'],capture_output=True,text=True)
        if r.returncode==0:
            return json.loads(r.stdout)
        time.sleep(20*(att+1))
    raise SystemExit('fail '+qs+r.stderr[:200])
a=start; step=datetime.timedelta(hours=6); n=0
while a<end:
    b=min(a+step,end)
    d=q(a,b,1); tot=d['total_count']
    if tot>1000 and step>datetime.timedelta(minutes=2):
        step=step/2; continue
    items=d['items']; page=1
    while len(items)<min(tot,1000) and page<10:
        page+=1; time.sleep(2.1); items+=q(a,b,page)['items']
    for it in items:
        out.write(f"{it['number']}\t{it['user']['login']}\t{it['created_at']}\t{it['title']}\n"); n+=1
    out.flush()
    print(a,b,tot,n,flush=True)
    a=b; time.sleep(2.1)
    if tot<300: step=min(step*2,datetime.timedelta(hours=12))
print('DONE',n)
