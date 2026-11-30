import ctypes
lib6=ctypes.CDLL('/tmp/claude-0/wf/scratch/ls2c/libtiler6.so')
lib6.tile.restype=ctypes.c_int
lib6.tile.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),ctypes.c_longlong,ctypes.POINTER(ctypes.c_int)]
lib6.lastnodes.restype=ctypes.c_longlong
def ctile6(B,s,lim):
    ks=sorted(B,reverse=True)
    arr=(ctypes.c_int*len(ks))(*ks); out=(ctypes.c_int*(4*len(ks)))()
    r=lib6.tile(s,len(ks),arr,int(lim),out)
    if r==1: return {ks[i]:tuple(out[4*i:4*i+4]) for i in range(len(ks))}
    if r==0: return False
    return None
