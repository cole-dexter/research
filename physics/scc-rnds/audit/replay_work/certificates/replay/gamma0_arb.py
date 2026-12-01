"""Rigorous enclosure of HV's gamma_0 = mu(r_P) nu_min/4 = sqrt(mu(r_P)(2-3M/r_P))/(2 r_P) for the r19 instance (Claude).
Photon sphere: (f/r^2)' = 0  <=>  r^2 - 3 M r + 2 Q^2 = 0 (Lambda cancels), r_P = (3M + sqrt(9M^2 - 8Q^2))/2."""
from flint import arb, ctx
ctx.prec = 200
F = lambda p, q: arb(p) / arb(q)
Lam, M, Q2 = F(1200, 4301), F(6903, 8602), F(3002, 4301)
km = F(20580, 1552661)
rP = (3 * M + (9 * M * M - 8 * Q2).sqrt()) / 2
mu = 1 - 2 * M / rP + Q2 / rP ** 2 - Lam * rP ** 2 / 3
g0 = (mu * (2 - 3 * M / rP)).sqrt() / (2 * rP)
print("r_P =", rP.str(20)); print("mu(r_P) =", mu.str(20)); print("gamma0 =", g0.str(20), " gamma0/k- =", (g0 / km).str(20))
print("alpha0 = 0.6 k- < gamma0 :", (F(3, 5) * km < g0))
