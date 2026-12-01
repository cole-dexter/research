"""Generalisation of proof/local2.py to the potentials sum zeta_i r_i^(-2 alpha), alpha > 0.
With t = alpha/(alpha+1) in (0,1):  equilibrium map zeta_i ~ lambda_i r_i^(2 alpha + 2);
planar Hessian ~ (2 alpha + 2) M - I, degenerate iff |m| = t, minimum iff |m| < t;
tangent line of the caustic L_i = (k . u_i) / r_i^(2 alpha + 1), so Lhat_i(v) = (k . d_i)/rho_i^(alpha+1);
c ~ chat = sum_i s_i^(4 alpha + 3) (lambda_j lambda_k)^(4 alpha + 2) (Lhat_j D Lhat_k - Lhat_k D Lhat_j).
Inputs: unit vectors u_i, mu with |mu| = t (lambda = barycentric coordinates of mu in triangle e_i = u_i^2)."""
import numpy as np
from jets import Jet, X, Y
def powj(f, p):
    """Jet power f^p for positive f (numpy coefficients)."""
    v = f.c[0]**p
    return f.compose(v, p*f.c[0]**(p-1), p*(p-1)*f.c[0]**(p-2))
def quantities(cu, su, mu, alpha):
    zero, one = 0.0, 1.0; t = alpha/(alpha+1.0)
    e = [(cu[i]*cu[i]-su[i]*su[i], 2*cu[i]*su[i]) for i in range(3)]
    area = lambda P, Q, R: (Q[0]-P[0])*(R[1]-P[1]) - (Q[1]-P[1])*(R[0]-P[0])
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
        li = lam[i]*(1 + ox*y - oy*x)
        dx = cu[i] + kap[i]*x; dy = su[i] + kap[i]*y; rh = dx*dx + dy*dy
        mr = mr + li*(dx*dx-dy*dy)/rh; mi = mi + li*(2*dx*dy)/rh
        d.append((dx, dy)); rho.append(rh)
    m2 = mr*mr + mi*mi
    G = m2 - t*t
    Gx, Gy = G.c[1], G.c[2]; gradG2 = Gx*Gx + Gy*Gy
    tx, ty = -Gy, Gx
    dtx = -(G.c[4]*tx + G.c[5]*ty); dty = G.c[3]*tx + G.c[4]*ty
    absm = m2.sqrt(np.sqrt)
    out = {}
    for name, k in (("a", (-mi, mr + absm)), ("b", (absm - mr, -mi))):
        k0 = (k[0].c[0], k[1].c[0]); dk = (k[0].c[1]*tx + k[0].c[2]*ty, k[1].c[1]*tx + k[1].c[2]*ty)
        q = k0[0]*ty - k0[1]*tx
        dq = dk[0]*ty - dk[1]*tx + k0[0]*dty - k0[1]*dtx
        Lj = [(k[0]*d[i][0] + k[1]*d[i][1])/powj(rho[i], alpha+1.0) for i in range(3)]
        L0 = [j.c[0] for j in Lj]; L1 = [j.c[1]*tx + j.c[2]*ty for j in Lj]
        chat = 0.0
        for i in range(3):
            j, kk = (i+1) % 3, (i+2) % 3
            chat = chat + np.abs(s[i])**(4*alpha+3)*np.sign(s[i])*np.abs(lam[j]*lam[kk])**(4*alpha+2)*(L0[j]*L1[kk] - L0[kk]*L1[j])
        out[name] = dict(q=q, dq=dq, chat=chat, knorm2=k0[0]*k0[0]+k0[1]*k0[1], kt=k0[0]*tx+k0[1]*ty)
    return dict(lam=lam, s=s, N=N, gradG2=gradG2, G0=G.c[0], **out)
