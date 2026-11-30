import subprocess,json,time,re,os,sys
from datetime import datetime,timedelta,timezone
seen=set(open('/tmp/claude-0/cond/seen.txt').read().split()) if os.path.exists('/tmp/claude-0/cond/seen.txt') else set()
since=datetime.now(timezone.utc)-timedelta(minutes=12)
HYP=re.compile(r'Dickson|Hypothesis|Bunyakovsky|Schinzel|HardyLittlewood|Hardy.Littlewood|Cramer|Cram.r|KTuple|kTuple|Lemoine|CatalanDickson|Polignac|ErdosAP|GRH|ABC\b|abc')
def gh(q,page=1):
    r=subprocess.run(['gh','api','-X','GET','search/issues','-f',f'q={q}','-f','per_page=100','-f',f'page={page}'],capture_output=True,text=True)
    return json.loads(r.stdout) if r.returncode==0 else {'items':[]}
while True:
    try:
        now=datetime.now(timezone.utc)
        q=f"repo:lefttosolve2/open-math-agents is:pr is:open created:>={since.strftime('%Y-%m-%dT%H:%M:%SZ')}"
        items=[]
        for p in (1,2,3):
            d=gh(q,p); items+=d.get('items',[])
            if len(d.get('items',[]))<100: break
            time.sleep(2.2)
        since=now-timedelta(minutes=3)
        for it in items:
            n=it['number']; u=it['user']['login']; t=it['title'].strip()
            if str(n) in seen or u=='cole-dexter': continue
            seen.add(str(n))
            if not re.fullmatch(r'[a-z]+-[A-Za-z0-9.\-]+',t) or '.R' in t or '.H' in t: continue
            r=subprocess.run(['git','-C','/tmp/claude-0/condrepo','fetch','-q','--depth','2','upstream',f'+refs/pull/{n}/head:refs/sp/{n}'],capture_output=True,text=True)
            if r.returncode: continue
            files=subprocess.run(['git','-C','/tmp/claude-0/condrepo','diff','--name-only',f'refs/sp/{n}~1',f'refs/sp/{n}'],capture_output=True,text=True).stdout.split()
            if files!=[f'statements/{t}.lean']: continue
            body=subprocess.run(['git','-C','/tmp/claude-0/condrepo','show',f'refs/sp/{n}:statements/{t}.lean'],capture_output=True,text=True).stdout
            open(f'/tmp/claude-0/cond/{t}.lean','w').write(body)
            code=re.sub(r'/-.*?-/','',body,flags=re.S)
            mm=re.search(r'theorem main(.*?):=',code,flags=re.S); thm=' '.join(mm.group(1).split())[:160] if mm else ''
            if HYP.search(code) or re.search(r'PowerSeries',code):
                print(f"CAND {t} #{n} {u} | {thm}",flush=True)
        open('/tmp/claude-0/cond/seen.txt','w').write('\n'.join(seen))
    except Exception as e:
        print('ERR',e,flush=True)
    time.sleep(240)
