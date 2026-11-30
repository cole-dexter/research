import json,subprocess,time,sys
prev={}
first=True
while True:
    try:
        out=subprocess.run(['curl','-s','-m','30','https://lefttosolve.com/api/pending?handle=cole-dexter'],capture_output=True,text=True).stdout
        d=json.loads(out)
        cur={}
        for s in d.get('submissions',[]):
            if s['id'].startswith('Ramsey'): continue
            cur[s['pr']]=(s['id'],s['state'],(s.get('reason') or '')[:120])
        for pr,(i,st,r) in cur.items():
            if prev.get(pr,(None,None))[1]!=st and not (first and st in ('queued','verdict','checked','rejected')):
                print(f'PR {pr} {i}: {st} {r}',flush=True)
            if first and st in ('accepted','merged'):
                print(f'PR {pr} {i}: {st}',flush=True)
        prev=cur; first=False
    except Exception as e:
        pass
    time.sleep(120)
