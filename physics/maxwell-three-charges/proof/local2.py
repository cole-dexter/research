"""Regularised pointwise quantities on the closed domain K-bar (see notes/verification.md).

Inputs: unit vectors u_i = (cu_i, su_i) from the charges to the point x (x = origin), and
mu = (mu_x, mu_y) with |mu| = 1/3.  lambda = barycentric coordinates of mu in the triangle e_i = u_i^2.
s_i = u_j x u_k > 0 (cyclic).  Length unit: kappa_i = 1/r_i = lambda_i s_j s_k / N,  N = sum_i lambda_i s_j s_k.
Local expansions in the displacement v = (x, y) of the point inside the fixed triangle:
  lambda_i(v) = lambda_i (1 + omega_i x v),  omega_i = (lambda_k s_j u_j - lambda_j s_k u_k)/N
  d_i(v)/r_i  = u_i + kappa_i v              (vector from charge i to the point, in units of r_i)
  e_i(v)      = (d_i/|d_i|)^2,   m(v) = sum lambda_i(v) e_i(v),   G = |m|^2 - 1/9
  k(v)        = kernel direction (two representations a, b)
  Lhat_i(v)   = (k . d_i/r_i) / |d_i/r_i|^3   ( = L_i / kappa_i^2 )
Outputs: gradG2, per representation: q = k x tau, dq = D_tau q, chat = sum_i s_i^5 lambda_j^4 lambda_k^4 (Lhat_j Lhat_k' - Lhat_k Lhat_j')
with tau = (-G_y, G_x) and ' = D_tau.  Generic over the number type via `nm` (sqrt, zero, one)."""
from jets import Jet, X, Y
def quantities2(cu, su, mu, nm):
    zero, one = nm.zero, nm.one
    e = [(cu[i]*cu[i]-su[i]*su[i], 2*cu[i]*su[i]) for i in range(3)]
    def area(P, Q, R): return (Q[0]-P[0])*(R[1]-P[1]) - (Q[1]-P[1])*(R[0]-P[0])
    A = area(e[0], e[1], e[2])
    lam = [area(mu, e[1], e[2])/A, area(e[0], mu, e[2])/A, area(e[0], e[1], mu)/A]
    cr = lambda i, j: cu[i]*su[j]-su[i]*cu[j]
    s = [cr(1, 2), cr(2, 0), cr(0, 1)]
    N = lam[0]*s[1]*s[2] + lam[1]*s[2]*s[0] + lam[2]*s[0]*s[1]
    kap = [lam[0]*s[1]*s[2]/N, lam[1]*s[2]*s[0]/N, lam[2]*s[0]*s[1]/N]
    x = X(zero, one); y = Y(zero, one)
    mr = Jet(zero); mi = Jet(zero); d = []; rho = []
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        ox = (lam[k]*s[j]*cu[j] - lam[j]*s[k]*cu[k])/N; oy = (lam[k]*s[j]*su[j] - lam[j]*s[k]*su[k])/N
        li = lam[i]*(1 + ox*y - oy*x)                       # omega x v = ox*y - oy*x
        dx = cu[i] + kap[i]*x; dy = su[i] + kap[i]*y
        rh = dx*dx + dy*dy
        mr = mr + li*(dx*dx-dy*dy)/rh; mi = mi + li*(2*dx*dy)/rh
        d.append((dx, dy)); rho.append(rh)
    G = mr*mr + mi*mi - one/9
    Gx, Gy = G.c[1], G.c[2]; gradG2 = Gx*Gx + Gy*Gy
    tx, ty = -Gy, Gx
    dtx = -(G.c[4]*tx + G.c[5]*ty); dty = G.c[3]*tx + G.c[4]*ty
    absm = (mr*mr + mi*mi).sqrt(nm.sqrt)
    out = {}
    for name, k in (("a", (-mi, mr + absm)), ("b", (absm - mr, -mi))):
        k0 = (k[0].c[0], k[1].c[0]); dk = (k[0].c[1]*tx + k[0].c[2]*ty, k[1].c[1]*tx + k[1].c[2]*ty)
        q = k0[0]*ty - k0[1]*tx
        dq = dk[0]*ty - dk[1]*tx + k0[0]*dty - k0[1]*dtx
        Lj = [(k[0]*d[i][0] + k[1]*d[i][1])/(rho[i]*rho[i].sqrt(nm.sqrt)) for i in range(3)]
        L0 = [j.c[0] for j in Lj]; L1 = [j.c[1]*tx + j.c[2]*ty for j in Lj]
        l4 = [l*l*l*l for l in lam]; s5 = [t*t*t*t*t for t in s]
        chat = zero
        for i in range(3):
            j, kk = (i+1) % 3, (i+2) % 3
            chat = chat + s5[i]*l4[j]*l4[kk]*(L0[j]*L1[kk] - L0[kk]*L1[j])
        out[name] = dict(q=q, dq=dq, chat=chat, knorm2=k0[0]*k0[0]+k0[1]*k0[1], kt=k0[0]*tx+k0[1]*ty)
    return dict(lam=lam, s=s, N=N, kap=kap, gradG2=gradG2, G0=G.c[0], **out)
