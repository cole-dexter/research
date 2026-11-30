import json,urllib.request,concurrent.futures,time,sys
logins=[l.strip() for l in open('/tmp/claude-0/rev/open_pr_logins.txt') if l.strip()]
def fetch(h):
    out=[]; url=f'https://lefttosolve.com/api/pending?handle={h}&view=open-rejections'
    for att in range(3):
        try:
            d=json.load(urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'lts-client'}),timeout=40))
            out+=d.get('submissions',[])
            nxt=d.get('next')
            pages=0
            while nxt and pages<20:
                u=nxt if nxt.startswith('http') else 'https://lefttosolve.com'+nxt
                d=json.load(urllib.request.urlopen(urllib.request.Request(u,headers={'User-Agent':'lts-client'}),timeout=40)); out+=d.get('submissions',[]); nxt=d.get('next'); pages+=1
            return h,out
        except Exception as e:
            time.sleep(2+att*3)
    return h,None
res={}; fails=[]
with concurrent.futures.ThreadPoolExecutor(6) as ex:
    for h,o in ex.map(fetch,logins):
        if o is None: fails.append(h)
        else: res[h]=o
json.dump(res,open('/tmp/claude-0/rev/all_open_rejections.json','w'))
print('handles',len(res),'fails',len(fails),'rejections',sum(len(v) for v in res.values()))
