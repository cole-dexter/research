"""Emit a Lean kernel arithmetic certificate for the semibandwidth-seven case."""
from pathlib import Path
import sys
import numpy as np
from pade import P, certify, trim

def extended(a, b):
    def minus_product(x, q, y):
        v = np.convolve(q,y) % P
        sz=max(len(v),len(x))
        vv=np.pad(v,(0,sz-len(v)))
        xx=np.pad(x,(0,sz-len(x)))
        return trim((xx-vv)%P)
    # u and v track a combination of the original input polynomials.
    one=np.array([1],dtype=np.int64)
    zero=np.array([],dtype=np.int64)
    ua,ub=one,zero
    va,vb=zero,one
    while len(b):
        rem = a.copy()
        q=np.zeros(max(1,len(a)-len(b)+1),dtype=np.int64)
        inv=pow(int(b[-1]),-1,P)
        while len(rem)>=len(b):
            m=len(rem)-len(b); c=int(rem[-1])*inv%P
            q[m]=c
            rem[m:] = (rem[m:] - c*b)%P
            rem=trim(rem)
        u=minus_product(ua,q,ub) if len(ub) else ua
        v=minus_product(va,q,vb) if len(vb) else va
        a,b,ua,ub,va,vb=b,rem,ub,u,vb,v
    assert len(a)==1
    inv=pow(int(a[0]),-1,P)
    return ua*inv%P, va*inv%P

def digits(xs,width):
    return int.from_bytes(b''.join(int(x).to_bytes(width//8,'little') for x in xs),'little')

def generate(seq,out):
    k,d,w=7,1780,24
    bits=2*k; lanes=2**bits; full=2**(w*lanes)-1; units=full//(2**w-1)
    blocks=[2**j for j in range(bits)]
    mask=[full//(2**(w*b)+1) for b in blocks]
    def compact(v):
        v &= mask[0]
        for j in range(bits-1):
            v=(v|v>>(w*blocks[j]))&mask[j+1]
        return v
    def advance(v):
        odd=compact(v>>w); total=compact(v)
        for j in range(bits):
            if j+1!=k: total+=(odd&mask[j])<<(w*blocks[j])
        for m in [8,4,2,1]:
            c=m*P
            flag=(total+(2**(w-1)-c)*units)&(units<<(w-1))
            total-=c*(flag>>(w-1))
        return total
    seq=seq[:2*d+1]; assert len(seq)==2*d+1
    pp,qq=certify(seq,d); u,v=extended(pp,qq)
    head=Path('PackedTransfer.lean').read_text().replace('end Displacement','')
    head += """
/-- Verify a contiguous block of output residues and its outgoing frontier. -/
def checkBlock (k : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, s, target => s == target
  | n+1, data, s, target =>
    ((s >>> boundaryShift k) &&& (laneBase-1)) == (data &&& (2^64-1)) &&
      checkBlock k n (data >>> 64) (advance k s) target

/-- Check that each of the first n base-2^64 digits is divisible by 65521. -/
def vanishes : Nat → Nat → Bool
  | 0, _ => true
  | n+1, a => ((a &&& (2^64-1)) % prime == 0) && vanishes n (a >>> 64)

def k7terms : Nat := NUMERALS
"""
    head=head.replace('NUMERALS',hex(digits(seq,64)))
    code=[head,'def checkpoint0 : Nat := 1 <<< boundaryShift 7\n']
    state=1<<(w*(2**k-1))
    shift=w*(2**k-1)
    blocklength=150
    for ix,start in enumerate(range(0,len(seq),blocklength)):
        block=seq[start:start+blocklength]
        for t in block:
            assert (state>>shift)&(2**w-1)==t
            state=advance(state)
        code.append(f'def checkpoint{ix+1} : Nat := {hex(state)}\n')
        code.append(f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\ntheorem block_{ix} :\n    checkBlock 7 {len(block)} (k7terms >>> {64*start}) checkpoint{ix} checkpoint{ix+1} = true := by decide +kernel\n')
    for key,vs in [('p7',pp),('q7',qq),('u7',u),('v7',v)]:
        code.append(f'def {key} : Nat := {hex(digits(vs,64))}\n')
    code.append("""
/- Low coefficients of Q*S-P are zero modulo the prime. The subtraction is digitwise
because each coefficient of P is smaller than the prime. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pade_congruence :
    vanishes 3560 (q7 * (k7terms >>> 64) + prime * ((2^(64*3560)-1)/(2^64-1)) - p7) = true := by
  decide +kernel

/- Coefficients of U*P+V*Q-1 are zero modulo the prime, including the top degree. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem bezout_identity :
    vanishes 3561 (u7*p7 + v7*q7 + (prime-1)) = true := by decide +kernel

theorem degrees :
    q7 >>> (64*1780) = 1 ∧ p7 < 2^(64*1780) ∧
    u7 < 2^(64*1780) ∧ v7 < 2^(64*1780) := by decide +kernel

end Displacement
""")
    s = '\n'.join(code).replace('end Displacement',Path('bounds_fragment.txt').read_text().rstrip() + '\n\nend Displacement')
    Path(out).write_text('-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra\n'+s)
if __name__=='__main__':
    generate([int(x) for x in Path(sys.argv[1]).read_text().splitlines()],sys.argv[2])
