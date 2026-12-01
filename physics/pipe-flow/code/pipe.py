"""Chebyshev collocation for linearised pipe Poiseuille flow, U=1-r^2.
Modes exp(i(alpha z + n theta) + lam t).  Two independent formulations:
  prim(): primitive variables (u_r,u_th,u_z,p) on half-grid with parity
  cwz():  Chen-Wei-Zhang (W,U) formulation, W=r u_r, U = x_perp . Laplacian(u)   (n != 0)
"""
import numpy as np, scipy.linalg as sla

def cheb(N):
    x = np.cos(np.pi*np.arange(N+1)/N)
    c = np.hstack([2, np.ones(N-1), 2])*(-1)**np.arange(N+1)
    X = np.tile(x, (N+1, 1)).T
    dX = X - X.T
    D = np.outer(c, 1/c)/(dX+np.eye(N+1))
    D -= np.diag(D.sum(axis=1))
    return D, x

def half(N):
    """N odd -> h=(N+1)/2 points r in (0,1]; returns r, and (D1,D2) for even(+1)/odd(-1) parity."""
    assert N % 2 == 1
    D, x = cheb(N); D2 = D@D; h = (N+1)//2
    def fold(M, p): return M[:h, :h] + p*M[:h, ::-1][:, :h]
    return x[:h], {+1: (fold(D, 1), fold(D2, 1)), -1: (fold(D, -1), fold(D2, -1))}

def prim(Re, al, n, N=61):
    r, DD = half(N); h = len(r)
    pz = 1 if n % 2 == 0 else -1          # parity of u_z, p
    pr = -pz                               # parity of u_r, u_th
    D1r, D2r = DD[pr]; D1z, D2z = DD[pz]
    I = np.eye(h); R1 = np.diag(1/r); R2 = np.diag(1/r**2)
    U = np.diag(1-r**2); Up = np.diag(-2*r)
    Lr = D2r + R1@D1r - n*n*R2 - al*al*I   # scalar Laplacian on r-parity fields
    Lz = D2z + R1@D1z - n*n*R2 - al*al*I
    Z = np.zeros((h, h))
    A = np.block([
        [-1j*al*U + (Lr-R2)/Re, -2j*n*R2/Re, Z, -D1z],
        [2j*n*R2/Re, -1j*al*U + (Lr-R2)/Re, Z, -1j*n*R1],
        [-Up, Z, -1j*al*U + Lz/Re, -1j*al*I],
        [D1r + R1, 1j*n*R1, 1j*al*I, Z]]).astype(complex)
    B = np.zeros((4*h, 4*h), complex); B[:3*h, :3*h] = np.eye(3*h)
    for k in range(3):                     # no slip at r=1 (index 0)
        A[k*h, :] = 0; A[k*h, k*h] = 1; B[k*h, :] = 0
    w = sla.eig(A, B, right=False)
    w = w[np.isfinite(w)]
    return w[np.abs(w) < 1e3*(1+abs(al))]

def cwz(Re, al, n, N=61):
    """s U = nu(2 Dh U - Dh1* Dh1 W) - i l (1-r^2) U
       s Dh1 W = nu Dh1 U - i l (1-r^2) Dh1 W - 4 i n^2 l W/(n^2+r^2 l^2)
       W(1)=W'(1)=0, Dh1 W(1)=U(1).   (n != 0, l=alpha != 0)"""
    nu = 1/Re; l = al
    r, DD = half(N); h = len(r)
    p = 1 if n % 2 == 0 else -1
    D1, D2 = DD[p]
    I = np.eye(h); R1 = np.diag(1/r); R2 = np.diag(1/r**2)
    g = n*n + r*r*l*l
    Dh = D2 + R1@D1 - n*n*R2 - l*l*I
    Dh1 = Dh - np.diag(2*r*l*l/g)@D1
    # Dh1* f = Dh f + (1/r) d/dr( 2 r^2 l^2 f / g )
    Dh1s = Dh + R1@D1@np.diag(2*r*r*l*l/g)
    V = np.diag(1-r*r)
    A = np.block([[2*nu*Dh - 1j*l*V, -nu*Dh1s@Dh1],
                  [nu*Dh1, -1j*l*V@Dh1 - np.diag(4j*n*n*l/g)]]).astype(complex)
    B = np.block([[I, 0*I], [0*I, Dh1]]).astype(complex)
    A[0, :] = 0; A[0, :h] = -I[0]; A[0, h:] = Dh1[0]; B[0, :] = 0   # Dh1 W(1) = U(1)
    A[h, :] = 0; A[h, h] = 1; B[h, :] = 0                            # W(1)=0
    A[h+1, :] = 0; A[h+1, h:] = D1[0]; B[h+1, :] = 0                 # W'(1)=0
    w = sla.eig(A, B, right=False)
    w = w[np.isfinite(w)]
    return w[np.abs(w) < 1e3*(1+abs(al))]

def lead(Re, al, n, N=61, f=prim):
    w = f(Re, al, n, N)
    return w[np.argsort(-w.real)]

if __name__ == "__main__":
    np.set_printoptions(precision=10, linewidth=150)
    print("Meseguer-Trefethen Re=3000 al=1 n=1: -0.0519731112828 - 0.948360222...i (their sign conv)")
    for N in (41, 61, 81):
        print(N, "prim", lead(3000, 1, 1, N)[:4])
        print(N, "cwz ", lead(3000, 1, 1, N, cwz)[:4])
    for N in (41, 61): print("n=0", N, lead(3000, 1, 0, N)[:3])
    for N in (41, 61): print("n=2", N, lead(3000, 1, 2, N)[:2], lead(3000, 1, 2, N, cwz)[:2])
