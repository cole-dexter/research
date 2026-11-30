import subprocess,os
R='/tmp/claude-0/sudrepo'
if not os.path.isdir(R+'/.git'):
    subprocess.run(['git','init','-q',R]); subprocess.run(['git','-C',R,'remote','add','upstream','https://github.com/lefttosolve2/open-math-agents.git'])
items=[l.rstrip('\n').split('\t') for l in open('/tmp/claude-0/sud_solo.tsv') if l.strip()]
items=[(n,t) for n,t,s in items if s=='new']
for k in range(0,len(items),25):
    batch=items[k:k+25]
    refs=[f'+refs/pull/{n}/head:refs/s/{n}' for n,t in batch]
    subprocess.run(['git','-C',R,'fetch','-q','--depth','1','upstream']+refs,capture_output=True)
    for n,t in batch:
        r=subprocess.run(['git','-C',R,'show',f'refs/s/{n}:statements/{t}.lean'],capture_output=True,text=True)
        if r.returncode==0: open(f'/tmp/claude-0/sud/{t}.lean','w').write(r.stdout)
    print(k+len(batch),flush=True)
print('done',flush=True)
