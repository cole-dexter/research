import sys, random
sys.argv=[sys.argv[0]]+sys.argv[1:]
exec(open('/tmp/claude-0/wf/scratch/ls0py/arr.py').read().split("random.seed(")[0])
exec("def chambers3"+open('/tmp/claude-0/wf/scratch/ls0py/arr.py').read().split("def chambers3")[1])
random.seed(int(sys.argv[2]))
n=int(sys.argv[1])
for trial in range(int(sys.argv[3])):
    planes=[tuple(random.gauss(0,1) for _ in range(4)) for _ in range(n)]
    ch=chambers3(planes)
    print(n,len(ch),test(ch,3)); sys.stdout.flush()
