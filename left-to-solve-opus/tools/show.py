import re,sys
for i in sys.argv[1:]:
    s=open(f'/home/user/open-math-agents/statements/{i}.lean').read()
    m=re.search(r'#\s*(.*)',s); title=m.group(1) if m else ''
    body=re.sub(r'/-.*?-/','',s,flags=re.S)
    body=re.sub(r'--.*','',body)
    body=re.sub(r'\n\s*\n+','\n',body)
    body=body.replace('import Mathlib\n','')
    print('=====',i,'|',title[:150]); print(body.strip()[:1800])
