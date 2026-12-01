"""Pointwise quantities on the fold hypersurface in 'direction' coordinates.

A point of K: directions phi_1, phi_2, phi_3 of the unit vectors u_i from the charges to the
equilibrium point x (taken as the origin), and beta, with  mu = sum_i lambda_i e^{2 i phi_i} = (1/3) e^{i beta};
lambda = barycentric coordinates of mu in the triangle with vertices e^{2 i phi_i}.
Distances r_i = s_i / lambda_i (overall scale free), s_i = sin(angle between u_j and u_k) > 0.
Charges at p_i = -r_i u_i.

Returned (generic over number type through the namespace `nm` providing sin, cos, sqrt, zero, one):
  gradG2   : |grad G|^2  with G = |m|^2 - 1/9          (condition (i): > 0)
  q, dq    : q = k x tau,  dq = D_tau q                 (condition (ii): not both zero)
  c        : (L x D_tau L) . zeta                       (condition (iii): != 0)
All are evaluated at x = 0 for the fixed triangle p_1 p_2 p_3; tau = (-G_y, G_x)."""
from jets import Jet, X, Y
def quantities(phi, beta, nm):
    zero, one = nm.zero, nm.one
    cu = [nm.cos(p) for p in phi]; su = [nm.sin(p) for p in phi]
    e = [(nm.cos(2*p), nm.sin(2*p)) for p in phi]
    mu = (nm.cos(beta)/3, nm.sin(beta)/3)
    def area(P, Q, R): return (Q[0]-P[0])*(R[1]-P[1]) - (Q[1]-P[1])*(R[0]-P[0])
    A = area(e[0], e[1], e[2])
    lam = [area(mu, e[1], e[2])/A, area(e[0], mu, e[2])/A, area(e[0], e[1], mu)/A]
    s = [cu[1]*su[2]-su[1]*cu[2], cu[2]*su[0]-su[2]*cu[0], cu[0]*su[1]-su[0]*cu[1]]   # sin(phi_k - phi_j), cyclic
    r = [s[i]/lam[i] for i in range(3)]
    px = [-r[i]*cu[i] for i in range(3)]; py = [-r[i]*su[i] for i in range(3)]
    x = X(zero, one); y = Y(zero, one)
    # barycentric coordinates as affine functions
    T2 = (px[1]-px[0])*(py[2]-py[0]) - (py[1]-py[0])*(px[2]-px[0])
    def bary(j, k): return ((px[j]-x)*(py[k]-y) - (py[j]-y)*(px[k]-x))/T2
    L = [bary(1, 2), bary(2, 0), bary(0, 1)]
    d = [(x-px[i], y-py[i]) for i in range(3)]
    rho = [d[i][0]*d[i][0] + d[i][1]*d[i][1] for i in range(3)]
    mr = sum((L[i]*(d[i][0]*d[i][0]-d[i][1]*d[i][1])/rho[i] for i in range(3)), Jet(zero))
    mi = sum((L[i]*(2*d[i][0]*d[i][1])/rho[i] for i in range(3)), Jet(zero))
    G = mr*mr + mi*mi - one/9
    Gx, Gy = G.c[1], G.c[2]
    gradG2 = Gx*Gx + Gy*Gy
    tx, ty = -Gy, Gx
    # d tau / ds = D(tau) . tau
    dtx = -(G.c[4]*tx + G.c[5]*ty); dty = G.c[3]*tx + G.c[4]*ty
    # kernel direction k: e^{2 i psi} = -m/|m|.  Use k = (mi, -(|m| + mr))... choose the representation
    # k_a = (-mi, mr + |m|)  [= 2|m| cos(psi') ...] or k_b = (|m| - mr, -mi); both are multiples of e^{i psi}
    absm = (mr*mr + mi*mi).sqrt(nm.sqrt)
    ka = (-mi, mr + absm); kb = (absm - mr, -mi)
    out = {}
    for name, k in (("a", ka), ("b", kb)):
        k0 = (k[0].c[0], k[1].c[0])
        dk = (k[0].c[1]*tx + k[0].c[2]*ty, k[1].c[1]*tx + k[1].c[2]*ty)
        q = k0[0]*ty - k0[1]*tx
        dq = dk[0]*ty - dk[1]*tx + k0[0]*dty - k0[1]*dtx
        # L_i = (k . d_i) / rho_i^{3/2}
        Lj = [(k[0]*d[i][0] + k[1]*d[i][1])/(rho[i]*rho[i].sqrt(nm.sqrt)) for i in range(3)]
        L0 = [j.c[0] for j in Lj]; L1 = [j.c[1]*tx + j.c[2]*ty for j in Lj]
        cr = [L0[1]*L1[2]-L0[2]*L1[1], L0[2]*L1[0]-L0[0]*L1[2], L0[0]*L1[1]-L0[1]*L1[0]]
        zeta = [lam[i]*r[i]*r[i]*r[i] for i in range(3)]
        c = cr[0]*zeta[0] + cr[1]*zeta[1] + cr[2]*zeta[2]
        out[name] = dict(q=q, dq=dq, c=c, knorm2=k0[0]*k0[0]+k0[1]*k0[1], L0=L0, cr=cr)
    return dict(lam=lam, r=r, s=s, gradG2=gradG2, tau=(tx, ty), G0=G.c[0], **out)
