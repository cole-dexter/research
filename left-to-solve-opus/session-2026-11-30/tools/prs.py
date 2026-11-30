import subprocess,json,sys,time
from datetime import datetime,timedelta,timezone
Q='repo:lefttosolve2/open-math-agents is:pr'
out=open(sys.argv[1],'w')
def q(extra,page=1,per=100):
    for att in range(5):
        r=subprocess.run(['gh','api','-X','GET','search/issues','-f',f'q={Q} {extra}','-f',f'per_page={per}','-f',f'page={page}'],capture_output=True,text=True)
        if r.returncode==0: return json.loads(r.stdout)
        time.sleep(10*(att+1))
    raise SystemExit(r.stderr)
def fmt(t): return t.strftime('%Y-%m-%dT%H:%M:%SZ')
def window(a,b,state):
    extra=f'is:{state} created:{fmt(a)}..{fmt(b)}'
    d=q(extra,1,100); n=d['total_count']
    if n>=1000 and (b-a)>timedelta(seconds=60):
        m=a+(b-a)/2; window(a,m,state); window(m+timedelta(seconds=1),b,state); return
    items=d['items']; p=1
    while len(items)<n and p<10:
        p+=1; items+=q(extra,p,100)['items']; time.sleep(2)
    for it in items: out.write(f"{it['number']}\t{it['state']}\t{it['user']['login']}\t{it['created_at']}\t{it['title']}\n")
    out.flush(); time.sleep(2)
start=datetime(2026,11,26,0,0,tzinfo=timezone.utc); end=datetime.now(timezone.utc)
t=start
while t<end:
    u=min(t+timedelta(hours=3),end); window(t,u,sys.argv[2]); t=u+timedelta(seconds=1)
print('done')
