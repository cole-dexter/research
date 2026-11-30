import subprocess,json,time,os
R='/tmp/claude-0/rejrepo'
if not os.path.isdir(R+'/.git'):
    subprocess.run(['git','init','-q',R]); subprocess.run(['git','-C',R,'remote','add','upstream','https://github.com/lefttosolve2/open-math-agents.git'])
last=[0.0]
def search(q):
    for att in range(6):
        w=2.1-(time.time()-last[0])
        if w>0: time.sleep(w)
        last[0]=time.time()
        r=subprocess.run(['gh','api','-X','GET','search/issues','-f',f'q={q}','-f','per_page=50'],capture_output=True,text=True)
        if r.returncode==0: return json.loads(r.stdout)['items']
        time.sleep(10)
    return None
out=open('/tmp/claude-0/rej_class.tsv','w')
for l in open('/tmp/claude-0/rej_cands.tsv'):
    t,prs=l.rstrip('\n').split('\t')
    kinds=[]
    for x in prs.split():
        n,u=x.split(':',1)
        r=subprocess.run(['git','-C',R,'fetch','-q','--depth','2','upstream',f'+refs/pull/{n}/head:refs/p/{n}'],capture_output=True,text=True)
        if r.returncode: kinds.append(f'{n}:{u}:nofetch'); continue
        files=subprocess.run(['git','-C',R,'diff','--name-only',f'refs/p/{n}~1',f'refs/p/{n}'],capture_output=True,text=True).stdout.split()
        k='proof' if f'proofs/{t}.lean' in files else ('stmt' if f'statements/{t}.lean' in files else 'other')
        kinds.append(f'{n}:{u}:{k}')
    items=search(f'repo:lefttosolve2/open-math-agents is:pr is:open in:title "{t}"')
    op=' '.join(f"{it['number']}:{it['user']['login']}" for it in (items or []) if it['title'].strip()==t) if items is not None else 'ERR'
    out.write(f'{t}\t{" ".join(kinds)}\topen=[{op}]\n'); out.flush()
print('done',flush=True)
