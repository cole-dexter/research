import json,subprocess,time,collections
seen=set()
while True:
    try:
        deps=[l.rstrip('\n').split('\t') for l in open('/tmp/claude-0/deps.tsv') if l.strip()]
        by=collections.defaultdict(list)
        for i,n,h in deps: by[h].append((i,int(n)))
        for h,items in by.items():
            rej={}; url=f'https://lefttosolve.com/api/pending?handle={h}&view=open-rejections'
            for _ in range(6):
                d=json.loads(subprocess.run(['curl','-s','-m','30',url],capture_output=True,text=True).stdout)
                for s in d.get('submissions',[]): rej[s['pr']]=(s.get('reason') or '')[:160]
                nxt=d.get('next')
                if not nxt: break
                url='https://lefttosolve.com'+nxt
            for i,n in items:
                if n in rej and (i,n) not in seen:
                    seen.add((i,n)); print(f'DEP_REJECTED {i} stmtPR #{n} by {h}: {rej[n]}',flush=True)
    except Exception as e: print('ERR',e,flush=True)
    time.sleep(1200)
