import json,subprocess,time
prev={}
first=True
closed=set(l.split()[1] for l in open('/tmp/claude-0/closed_prs.txt') if len(l.split())>1)
while True:
    try:
        closed=set(l.split()[1] for l in open('/tmp/claude-0/closed_prs.txt') if len(l.split())>1)
        out=subprocess.run(['curl','-s','-m','30','https://lefttosolve.com/api/pending?handle=cole-dexter'],capture_output=True,text=True).stdout
        d=json.loads(out)
        for s in d.get('submissions',[]):
            if s['id'].startswith('Ramsey'): continue
            pr=s['pr']; st=s['state']
            if st in ('rejected','accepted','merged') and prev.get(pr)!=st and not (first and st=='rejected' and pr<77000):
                tag=' PARKED-PR-REJECTED!' if (str(pr) in closed and st=='rejected') else ''
                print(f"PR {pr} {s['id']}: {st} {(s.get('reason') or '')[:120]}{tag}",flush=True)
            prev[pr]=st
        first=False
    except Exception: pass
    time.sleep(120)
