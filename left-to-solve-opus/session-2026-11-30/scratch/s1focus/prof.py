import cProfile, pstats, signal, sys
import dfs7
S=dfs7.Search(3,1,2,12,True,maxnodes=150000)
try:
    cProfile.run('S.run()','prof.out')
except Exception as e: print(e)
