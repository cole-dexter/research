# Specification of the finite verification

This file states, without reference to any code, exactly what the computer-assisted step proves.
An implementation is correct if it rigorously establishes the Claim below.

## Objects

Parameters `p` range over one of two charts.

**Chart A.** `p = (g1, g2, beta)`. Put `phi_1 = 0`, `phi_2 = g1`, `phi_3 = g1 + g2`,
`u_i = (cos phi_i, sin phi_i)`, `mu = (cos beta, sin beta)/3`, `e_i = u_i^2` as complex numbers
(`e_i = (cos 2 phi_i, sin 2 phi_i)`), and let `lambda = (lambda_1, lambda_2, lambda_3)` be the
barycentric coordinates of `mu` with respect to the triangle `e_1 e_2 e_3`
(`lambda_1 = area(mu, e_2, e_3)/area(e_1, e_2, e_3)` with signed areas, etc.).
Domain `K_A`: `2 pi/3 <= g1 <= 2.95`, `g1 >= g2 >= g3 := 2 pi - g1 - g2`, `0 <= beta <= 2 pi`,
and `lambda_i >= 0` for all `i`.

**Chart B.** `p = (g1, a, beta)`. Put `u_1 = (1, 0)`, `u_2 = (cos g1, sin g1)`, `e_1 = 1`,
`e_2 = u_2^2`, `e12 = a e_1 + (1 - a) e_2`, `mu = (cos beta, sin beta)/3`, `d = mu - e12`,
`t` = the positive root of `|e12 + t d|^2 = 1`, `e_3 = e12 + t d`,
`lambda_3 = 1/t`, `lambda_1 = a (1 - lambda_3)`, `lambda_2 = (1 - a)(1 - lambda_3)`,
`sin phi_3 = - sqrt((1 - Re e_3)/2)`, `cos phi_3 = Im e_3 / (2 sin phi_3)`, `u_3 = (cos phi_3, sin phi_3)`.
Domain `K_B`: `2.94 <= g1 <= pi`, `0 <= a <= 1`, `0 <= beta <= 2 pi`.

In both charts define, with indices cyclic (`j = i+1`, `k = i+2` mod 3) and `a x b = a_x b_y - a_y b_x`:

    s_i     = u_j x u_k
    N       = sum_i lambda_i s_j s_k
    kappa_i = lambda_i s_j s_k / N
    omega_i = (lambda_k s_j u_j - lambda_j s_k u_k) / N          (a vector)

Functions of a displacement `v = (x, y)` near `0`:

    lambda_i(v) = lambda_i (1 + omega_i x v)
    d_i(v)      = u_i + kappa_i v                                 (a vector)
    rho_i(v)    = |d_i(v)|^2
    m(v)        = sum_i lambda_i(v) * ( d_i(v)^2 as a complex number ) / rho_i(v)
                  i.e. Re m = sum lambda_i (d_ix^2 - d_iy^2)/rho_i,  Im m = sum lambda_i (2 d_ix d_iy)/rho_i
    G(v)        = |m(v)|^2 - 1/9
    k(v)        = one of  k_a = (-Im m, Re m + |m|),   k_b = (|m| - Re m, -Im m)
    Lhat_i(v)   = (k(v) . d_i(v)) / rho_i(v)^{3/2}

At `v = 0` (all derivatives are with respect to `v`, evaluated at `0`):

    tau   = (-G_y, G_x)
    D f   = tau_x f_x + tau_y f_y                      (derivative along tau)
    D tau = ( -(G_xy tau_x + G_yy tau_y),  G_xx tau_x + G_xy tau_y )
    gradG2 = G_x^2 + G_y^2
    q     = k x tau
    P     = ( D k x tau + k x D tau ) * ( k . tau )
    chat  = sum_i s_i^5 lambda_j^4 lambda_k^4 ( Lhat_j D Lhat_k - Lhat_k D Lhat_j )

(`G(0) = 0` identically on both charts, because `m(0) = mu`.)

## Claim

For every `p` in `K_A` and every `p` in `K_B`:

1. `N > 0`;
2. `gradG2 > 0`;
3. for at least one of the two choices `k = k_a`, `k = k_b` (the choice may depend on `p`, and must
   satisfy `|k(0)|^2 > 0`):  `chat < 0`  and  ( `q != 0`  or  `P > 0` ).

## Reference results (2026-12-01)

`proof/verify2.cpp` (interval arithmetic with outward rounding; first-order Taylor models in `p`;
second-order jets in `v`; adaptive bisection):

- Chart A: 127,090 boxes certified, 16,069 boxes certified to lie outside the domain, 0 undecided.
- Chart B: 112,535 boxes certified, 0 undecided.

Float ranges observed on the domains (not part of the proof): `N` in `[0.333, 0.778]`,
`gradG2` in `[0.12, 0.79]`; `chat < 0` with `chat/|k(0)|^2` in about `[-2.2e-3, -1e-5]`
(`chat` scales with `|k(0)|^2`, so for a fixed representation it tends to `0` where that
representation's `k(0)` vanishes: `beta -> pi` for `k_a`, `beta -> 0` for `k_b`).

## Independent replication (2026-12-01)

`replication/` (Rust, written from this specification alone, without access to `proof/`):
chart A 181,357 boxes certified, 23,246 outside, 0 undecided; chart B 110,689 certified, 0 undecided.
The box counts differ from the reference because the bisection rule differs.
