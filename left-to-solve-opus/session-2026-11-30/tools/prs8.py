import subprocess,json,sys,time
from datetime import datetime,timedelta,timezone
Q='repo:lefttosolve2/open-math-agents is:pr is:open'
out=open(sys.argv[1],'w')
last=[0.0]
def q(extra,page=1):
    for att in range(8):
        w=2.1-(time.time()-last[0])
        if w>0: time.sleep(w)
        last[0]=time.time()
        r=subprocess.run(['gh','api','-X','GET','search/issues','-f',f'q={Q} {extra}','-f','per_page=100','-f',f'page={page}'],capture_output=True,text=True)
        if r.returncode==0: return json.loads(r.stdout)
        print('err',r.stderr[:200],flush=True); time.sleep(15)
    raise SystemExit('fail')
def fmt(t): return t.strftime('%Y-%m-%dT%H:%M:%SZ')
def window(a,b):
    extra=f'created:{fmt(a)}..{fmt(b)}'
    d=q(extra,1); n=d['total_count']
    if n>1000:
        m=a+(b-a)/2; window(a,m); window(m+timedelta(seconds=1),b); return
    items=d['items']; p=1
    while len(items)<n and p<10:
        p+=1; items+=q(extra,p)['items']
    for it in items: out.write(f"{it['number']}\t{it['user']['login']}\t{it['created_at']}\t{it['title']}\n")
    out.flush(); print(fmt(a),fmt(b),n,flush=True)
start=datetime(2026,11,29,10,12,tzinfo=timezone.utc); end=datetime.now(timezone.utc)+timedelta(minutes=5)
t=start; step=timedelta(minutes=10)
while t<end:
    u=min(t+step,end); window(t,u); t=u+timedelta(seconds=1)
print('done',flush=True)
