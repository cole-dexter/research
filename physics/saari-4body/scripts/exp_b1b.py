import resource; resource.setrlimit(resource.RLIMIT_AS,(6*2**30,6*2**30))
from exp_b1 import *
import sys
which=sys.argv[1]
try:
    if which=='eq': measure(4,[1,1,1,1],12,'equal',tlimit=60)
    else: measure(4,None,8,'symbolic masses',tlimit=60)
except MemoryError: print('MemoryError (6 GB cap)')
