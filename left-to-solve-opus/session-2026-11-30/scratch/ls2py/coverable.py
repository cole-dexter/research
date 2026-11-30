import sys, ast, math, pickle
seeds=[]
for line in open('seeds21.out'):
    if line.startswith("SEED") or line.startswith("UNK"):
        tag,rest=line.split(" ",1)
        s=int(rest.split()[0]); txt=rest[rest.index("["):]; S=ast.literal_eval(txt[:txt.index("]")+1])
        m=0
        for k in S: m|=1<<k
        seeds.append((m,s,tag))
print("pool",len(seeds))
# all unions of pairwise disjoint seeds: BFS over antichains with index ordering
cov={0:[]}
frontier=[(0,-1,[])]
while frontier:
    nf=[]
    for m,last,lst in frontier:
        for i in range(last+1,len(seeds)):
            sm=seeds[i][0]
            if m&sm: continue
            nm=m|sm
            if nm not in cov:
                cov[nm]=lst+[i]
            nf.append((nm,i,lst+[i]))
    frontier=nf
print("coverable sets",len(cov))
sizes={}
for m,l in cov.items(): sizes[len(l)]=sizes.get(len(l),0)+1
print(sizes)
pickle.dump((seeds,cov),open('coverable.pkl','wb'))
