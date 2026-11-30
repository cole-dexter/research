import re,sys
sys.setrecursionlimit(100000)
SRC='/home/user/oma-w3/proofs/Green14.W_3_15.R1.H2.R1.H2.R2.H2.lean'
txt=open(SRC).read()
def const(name):
    m=re.search(r'private def '+name+r' : Nat := (0x[0-9a-f]+)',txt); return int(m.group(1),16)
board=218; stride=9
rails=const('rails'); kernel=const('kernel'); decode=const('decode'); blankMask=const('blankMask')
m=re.search(r'private def bases : Array Nat := #\[(.*?)\]',txt,re.S)
bases=[int(x,16) for x in re.findall(r'0x[0-9a-f]+',m.group(1))]
assert len(bases)==15
railsHigh=rails<<8
def point(p): return 1<<(stride*p)
# state = (cand, marked, refl, dbl, even, odd)
def erase(s,p):
    c=s[0]; return (c ^ (c & point(p)),)+s[1:]
def avoid(s,p):
    return ((s[2]<<(2*stride*p))>>(stride*(board-1))) | (s[3]>>(stride*p)) | ((s[4] if p%2==0 else s[5])<<(stride*((p+1)//2)))
def choose(s,p):
    q=point(p); un=avoid(s,p)
    return ((s[0]^(s[0]&un))|q, s[1]|q, s[2]|point(board-1-p), s[3]|point(2*p),
            (s[4]|point(p//2)) if p%2==0 else s[4], (s[5]|point(p//2)) if p%2==1 else s[5])
def activeMask(s): return ((s[0]+15*s[1])*kernel) & (511*rails)
def flags(m,limit):
    v=(railsHigh+limit*rails)-m
    if v<0: v=0
    return v & railsHigh
def firstBit(x): return x ^ (x & (x-1)) if x else 0
def findIndex(x): return (decode>>(12*(x%3299)))%4096
def readRow(m):
    i=findIndex(firstBit(m)); d=i//board+1
    return (max(i%board-14*d,0),d)
def readPoint(m): return findIndex(firstBit(m)<<8)
def progression(a,d): return bases[d-1]<<(stride*a)
def remaining(s,a,d): return s[0] & progression(a,d)
def inspect(s):
    vals=activeMask(s); zeros=flags(vals,0)
    bits=zeros if zeros else flags(vals,1)
    return None if bits==0 else readRow(bits)
initial=erase(choose(choose((blankMask,0,0,0,0,0),108),122),217)
def rawAction(s,row,p,allow):
    if row is not None:
        a,d=row
        if 0<d<=15 and a+14*d<board:
            left=remaining(s,a,d)
            if left==0: return ('conflict',)
            q=readPoint(left)
            if q<board and left==point(q): return ('forced',q)
            return ('unknown',)
        return ('unknown',)
    if allow and p<board: return ('split',p)
    return ('unknown',)
def propagate(s):
    """returns (state or None if conflict, steps)"""
    steps=0
    while True:
        row=inspect(s)
        if row is None: return s,steps
        act=rawAction(s,row,0,False)
        steps+=1
        if act[0]=='conflict': return None,steps
        if act[0]!='forced': raise Exception('unknown action')
        s=choose(s,act[1])
def fromBoard(may,red):
    s=(0,0,0,0,0,0)
    for p in range(board):
        b=point(p)
        c=s[0]|b if (may>>p)&1 else s[0]
        if (red>>p)&1:
            s=(c,s[1]|b,s[2]|point(board-1-p),s[3]|point(2*p),(s[4]|point(p//2)) if p%2==0 else s[4],(s[5]|point(p//2)) if p%2==1 else s[5])
        else: s=(c,)+s[1:]
    return s
def toBoard(s):
    may=0;red=0
    for p in range(board):
        if (s[0]>>(stride*p))&1: may|=1<<p
        if (s[1]>>(stride*p))&1: red|=1<<p
    return may,red
