import sys
# usage: pack.py certfile name chunk -> prints lean defs for stream `name : List Nat`
vals=[int(x) for x in open(sys.argv[1]).read().split()]
name=sys.argv[2]; CH=int(sys.argv[3])
chunks=[]
for i in range(0,len(vals),CH):
    w=1
    for v in reversed(vals[i:i+CH]): w=(w<<9)|v
    chunks.append(w)
out=[]
G=40
groups=[chunks[i:i+G] for i in range(0,len(chunks),G)]
for gi,g in enumerate(groups):
    out.append(f'private def {name}_{gi} : List Nat := ['+',\n  '.join(hex(w) for w in g)+']')
out.append(f'private def {name} : List Nat := '+' ++ '.join(f'{name}_{gi}' for gi in range(len(groups))))
print('\n'.join(out))
sys.stderr.write(f'entries={len(vals)} chunks={len(chunks)}\n')
