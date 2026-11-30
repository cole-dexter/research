import json,subprocess,time,os
STATE='/tmp/claude-0/pendwatch_state.json'
prev=json.load(open(STATE)) if os.path.exists(STATE) else {}
first=not prev
while True:
    try:
        closed=set(l.split()[1] for l in open('/tmp/claude-0/closed_prs.txt') if len(l.split())>1)
        out=subprocess.run(['curl','-s','-m','30','https://lefttosolve.com/api/pending?handle=cole-dexter'],capture_output=True,text=True).stdout
        d=json.loads(out)
        for s in d.get('submissions',[]):
            if s['id'].startswith('Ramsey'): continue
            pr=str(s['pr']); st=s['state']
            if st in ('rejected','accepted','merged') and prev.get(pr)!=st and not (first and st!='rejected') and not (first and int(pr)<77000):
                tag=' PARKED-PR-REJECTED!' if (pr in closed and st=='rejected') else ''
                print(f"PR {pr} {s['id']}: {st} {(s.get('reason') or '')[:120]}{tag}",flush=True)
            prev[pr]=st
        json.dump(prev,open(STATE,'w'))
        first=False
    except Exception as e: print('ERR',e,flush=True)
    time.sleep(120)
