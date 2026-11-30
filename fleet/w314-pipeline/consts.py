import re
ST=9
def consts(board,P=None):
    rails=0; kernel=0
    for d in range(1,15):
        for a in range(0,board):
            if a+13*d<board:
                rails|=1<<(ST*((d-1)*board+a+13*d))
        for t in range(14):
            kernel|=1<<(ST*((d-1)*board+(13-t)*d))
    n=14*board
    if P is None:
        P=n|1
        while True:
            seen=set(); ok=True
            for i in range(n):
                r=pow(2,ST*i+8,P)
                if r in seen: ok=False;break
                seen.add(r)
            if ok: break
            P+=2
    decode=0
    for i in range(n):
        decode|= i<<(12*pow(2,ST*i+8,P))
    return rails,kernel,decode,P
if __name__=="__main__":
    src=open("/home/user/open-math-agents/proofs/Green14.W_3_14.R1.H3.R1.H1.lean").read()
    def get(name): return int(re.search(r"private def %s : Nat := (0x[0-9a-f]+)"%name,src).group(1),16)
    r,k,dc,P=consts(182,2579)
    print("rails",r==get("rails"),"kernel",k==get("kernel"),"decode",dc==get("decode"))
    bm=sum(1<<(ST*p) for p in range(182) if p<=86 or p>=98)
    print("blank",bm==get("blankMask"))
    print("P185",consts(185)[3])
    m=re.search(r"private def bases : Array Nat := #\[(.*?)\]",src,re.S)
    bs=[int(x,16) for x in re.findall(r"0x[0-9a-f]+",m.group(1))]
    print(len(bs),all(bs[d-1]==sum(1<<(ST*t*d) for t in range(14)) for d in range(1,len(bs)+1)))
