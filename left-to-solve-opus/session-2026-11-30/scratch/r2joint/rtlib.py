import sys
sys.path.insert(0,'/tmp/claude-0/wf/scratch/r2joint')
from base2 import c_pp
def rt(x,b):
    if b%3==0: return 2+2*sum((-1)**k*x**k for k in range(2,b))
    return 2+2*sum((-1)**((k-1)//2)*x**k for k in range(1,b,2))
def y0(x,b): return (rt(x,b)*c_pp(x,b)-2)//x**b
