"""Independent computational-coordinate cross-check of the Schur block Fourier formula."""
import numpy as np
from anchors import F, classes, graph, harmonics, enc

def physical_h(vector):
    tensor = vector.reshape((3,)*8).copy()
    for site in range(4):
        local = np.moveaxis(tensor, (site,site+4), (0,1))
        traced = local[0,0]+local[1,1]+local[2,2]
        for j in range(3):
            local[j,j] -= traced / 2
    return tensor.reshape(81,81)

def audit(seed, random):
    g = graph(seed)
    omega = np.exp(2j*np.pi/3)
    phase = (2*np.sum(F * (F@g),axis=1)) % 3
    psi = omega**((F@F.T + phase[None,:]) % 3) / 9
    p = psi[0]
    D = np.array([p.conj()@physical_h(np.outer(p,e)) for e in np.eye(81)]).T
    assert np.max(abs(D-D.conj().T)) < 1e-13
    assert np.linalg.eigvalsh(D)[0] > 1/16-1e-13
    a,b = harmonics(g)
    f = (a+b*omega)/1296
    max_error = 0
    for k in range(80):
        s,sp,h = random.integers(0,81,3)
        hp = h if k % 5 else random.integers(0,81)
        t,tp = enc(F[h]-F[s]),enc(F[hp]-F[sp])
        left = np.outer(psi[sp],psi[t].conj())
        right = np.outer(psi[s],psi[tp].conj())
        l,r = physical_h(left),physical_h(right)
        direct_M = np.vdot(left,r)
        direct_R = np.vdot(p.conj()@l,np.linalg.solve(D,p.conj()@r))
        d = enc(F[s]+F[sp]-F[h])
        predict_M = f[d,enc(F[s]-F[sp])] if h==hp else 0
        predict_R = f[d,enc(-F[sp])]*f[d,s]/f[d,0] if h==hp else 0
        max_error = max(max_error,abs(predict_M-direct_M),abs(predict_R-direct_R))
    assert max_error < 2e-13, (seed,max_error)
    return max_error

if __name__=='__main__':
    rng=np.random.default_rng(4119)
    for seed,_ in classes():
        print(seed,audit(seed,rng))
