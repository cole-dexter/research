import subprocess,json,sys,time,re
from datetime import datetime,timedelta,timezone
Q='repo:lefttosolve2/open-math-agents is:pr is:closed is:unmerged'
out=open(sys.argv[1],'w'); last=[0.0]
def q(extra,page=1):
    for att in range(8):
        w=2.1-(time.time()-last[0])
        if w>0: time.sleep(w)
        last[0]=time.time()
        r=subprocess.run(['gh','api','-X','GET','search/issues','-f',f'q={Q} {extra}','-f','per_page=100','-f',f'page={page}'],capture_output=True,text=True)
        if r.returncode==0: return json.loads(r.stdout)
        time.sleep(15)
    return {'total_count':0,'items':[]}
def fmt(t): return t.strftime('%Y-%m-%dT%H:%M:%SZ')
def window(a,b):
    extra=f'closed:{fmt(a)}..{fmt(b)}'
    d=q(extra,1); n=d['total_count']
    if n>1000 and (b-a)>timedelta(minutes=2):
        m=a+(b-a)/2; window(a,m); window(m+timedelta(seconds=1),b); return
    items=d['items']; p=1
    while len(items)<n and p<10:
        p+=1; items+=q(extra,p)['items']
    for it in items: out.write(f"{it['number']}\t{it['user']['login']}\t{it['created_at']}\t{it['closed_at']}\t{it['title']}\n")
    out.flush(); print(fmt(a),fmt(b),n,flush=True)
start=datetime(2026,11,28,12,0,tzinfo=timezone.utc); end=datetime.now(timezone.utc)
t=start; step=timedelta(hours=2)
while t<end:
    u=min(t+step,end); window(t,u); t=u+timedelta(seconds=1)
print('done',flush=True)
