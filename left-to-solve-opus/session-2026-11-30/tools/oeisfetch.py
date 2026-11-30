import json,subprocess,time,sys,os
f=json.load(open('/tmp/claude-0/unf/free_sorted.json'))
ids=[x['id'][5:].upper() for x in f]
out={}
if os.path.exists('/tmp/claude-0/oeis/all.json'): out=json.load(open('/tmp/claude-0/oeis/all.json'))
todo=[i for i in ids if i not in out]
for b in range(0,len(todo),10):
    batch=todo[b:b+10]
    q='|'.join('id:'+i for i in batch)
    r=subprocess.run(['curl','-s','-m','60','-G','https://oeis.org/search','--data-urlencode','q='+q,'--data-urlencode','fmt=json'],capture_output=True,text=True)
    try:
        d=json.loads(r.stdout)
        res=d if isinstance(d,list) else (d.get('results') or [])
        for e in res:
            a='A%06d'%e['number']
            out[a]={k:e.get(k) for k in ['name','data','formula','comment','program','keyword','offset','example']}
    except Exception as ex:
        print('err',b,r.stdout[:100],file=sys.stderr); time.sleep(5)
    if b%200==0:
        json.dump(out,open('/tmp/claude-0/oeis/all.json','w')); print(b,len(out),flush=True)
    time.sleep(0.4)
json.dump(out,open('/tmp/claude-0/oeis/all.json','w')); print('done',len(out))
