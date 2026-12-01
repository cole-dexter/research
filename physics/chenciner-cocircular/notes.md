# Notes (2026-12-01): time-boxed look at the general-n question

**Outcome: no proof. One reformulation and one partial structural observation, both numerical.**

## Status of the problem
- Newtonian n = 7: no public claim found today (web-wide check), but a GitHub repository
  `GTommei/7-body-central-configurations` was created on 2026-11-29 for a paper titled
  "Centered co-circular central configurations of seven bodies" with interval-arithmetic certificates
  (empty at the time of checking). We therefore stopped the n = 7 box-covering effort.
- All n: no claim found.

## Variational reformulation
For masses `m > 0` in a fixed cyclic order on the unit circle let
`U(m, theta) = sum_{i<j} m_i m_j / r_ij` and `G(m) = min_theta U(m, theta)` (the minimiser is unique:
Cors-Hall-Roberts). By the envelope theorem `dG/dm_i = sum_j m_j / r_ij` at the minimiser, hence

> centred co-circular central configurations = critical points of `G` on the simplex `sum m = const`.

`G` is homogeneous of degree 2 and dihedrally symmetric, so the barycentre (equal masses, regular
n-gon) is always a critical point. Chenciner's question asks whether it is the only one.

## Lorentzian (concavity) observation
The Hessian of `G` is `A - B C^{-1} B^T` (Schur complement at the minimiser; `numerics/lorentz.py`).
- Near balanced masses it has exactly one positive eigenvalue (so `sqrt(G)` is locally concave and
  every critical point of `G` on the simplex there is a strict local maximum). For n = 7..24 this held
  on every sample with `4G/M^2 > 5/4`, the region to which Wang's criterion confines a counterexample,
  when mass ratios were moderate.
- It is **not** true globally: with some masses close to zero the Hessian acquires further positive
  eigenvalues, and for n = 16 such points occur inside `{4G/M^2 > 5/4}`. So "sqrt(G) is concave on the
  region allowed by Wang's criterion" is false for large n and cannot be the whole proof.
- Heuristic: with nearest-neighbour interactions only, `G = (sum_i sqrt(m_i m_{i+1}))^2 / (2 pi)`,
  whose square root is a sum of geometric means, hence concave.

A proof along these lines would need (a) the Lorentzian property on a region that provably contains
all critical points for every n (an a priori lower bound on mass ratios at a central configuration
would do), and (b) connectedness of that region. Neither is established.

## Other numerics
- Multi-start search, n = 4..20: only the regular n-gon (`numerics/explore.py`).
- n = 7 infeasibility certificates exist at every sampled non-regular configuration (`numerics/farkas.py`);
  the naive box covering needs too many boxes (`numerics/boxes.py`: about 6.5e6 already for n = 5).
