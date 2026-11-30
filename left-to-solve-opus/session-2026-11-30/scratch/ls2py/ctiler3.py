import ctypes
lib3=ctypes.CDLL('/tmp/claude-0/wf/scratch/ls2c/libtiler3.so')
lib3.tileg.restype=ctypes.c_int
lib3.tileg.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_int),ctypes.c_longlong,ctypes.POINTER(ctypes.c_int)]
lib3.lastnodes.restype=ctypes.c_longlong
def tileg(pieces,s,lim):
    # pieces: list of (label,w,h); sorted by max dim descending
    pieces=sorted(pieces,key=lambda p:-max(p[1],p[2]))
    n=len(pieces)
    W=(ctypes.c_int*n)(*[p[1] for p in pieces]); H=(ctypes.c_int*n)(*[p[2] for p in pieces]); out=(ctypes.c_int*(4*n))()
    r=lib3.tileg(s,n,W,H,int(lim),out)
    if r==1: return {pieces[i][0]:tuple(out[4*i:4*i+4]) for i in range(n)}
    if r==0: return False
    return None
