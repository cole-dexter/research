# Proof strategy and what remains

**Nothing in this file is proved unless marked "proved".**

## Conditions to verify (see `reformulation.md` for why they suffice)

Complex form: with `u_i = e^{i phi_i}` put `m(x) = sum_i lambda_i e^{2 i phi_i}`. Then `M` has
eigenvalues `(1 +- |m|)/2`, so

    D* = { |m| < 1/3 },   Sigma = { |m| = 1/3 },

and on `Sigma` the kernel direction `k = e^{i psi}` of the Hessian satisfies `e^{2 i psi} = -m/|m|`.

Tangent lines of the caustic (derived by differentiating the equilibrium equation and contracting
with `k`): at `x` on `Sigma` the tangent line of the caustic at `Phi(x)` is

    { zeta : sum_i L_i zeta_i = 0 },   L_i = (k . u_i) / r_i^2 = cos(phi_i - psi) / r_i^2,

i.e. the charge vectors whose field at `x` has no component along `k`. The caustic is the envelope
of these lines. Fix a line `l` with positive coefficients (it misses the open simplex). Then:

- (A)  `Sigma` is a single smooth closed curve bounding the disc `D*`
       (enough: `Sigma` is star-shaped about a point, `(x - c) . grad |m|^2 > 0` on `Sigma`).
- (B1) the cusp function `q = k . grad |m|^2` (zero iff `Sigma` is tangent to `k`) has exactly three
       sign changes around `Sigma`.
- (B2) `N = det(L, dL/ds, l) != 0` everywhere on `Sigma` (tangent direction strictly monotone in
       the affine chart `P^2 \ l`; `N` is defined up to a positive factor).

(A), (B1), (B2) + tricuspid lemma + degree argument  =>  at most one minimum  =>  at most 4 equilibria.

All three are sign conditions on the three-dimensional set `{(shape, x) : x in Sigma}`; (B1) follows
on a connected family once `q = 0 => dq/ds != 0` (cusps cannot be created or destroyed) and the
count is 3 at one shape.

## Degenerate shapes

Shape space modulo similarity and relabelling: `p_1 = 0, p_2 = 1, p_3 = (a, b)` with
`0 <= a <= 1/2`, `b > 0`, `(1 - a)^2 + b^2 <= 1`. The only non-compact direction is `b -> 0`.

### Flat limit (numerical evidence only)

For `b -> 0` the region `D*` shrinks to a neighbourhood of size `O(b)` of `p_3`, the charges with
four equilibria have `zeta_1/zeta_2 -> a^2/(1-a)^2` (so the saddle of the pair `p_1, p_2` lies under
`p_3`) and `zeta_3 = O(b^3)`. In scaled variables `x = a + b xi`, `y = b eta`:

    D*_0 = { xi^2 < (1 - eta)^2 (9 eta (1 - eta)/2 - 1) },
    Phi_0(xi, eta) = ( xi (2 - 3 eta)/(1 - eta),  eta (xi^2 + (1 - eta)^2)^{3/2} / (1 - eta) ),

independent of `a`. Physically: a unit point charge at the origin in the quadratic saddle
`(x - c_1)^2 - (y - c_2)^2/2` created by the two far charges, with equilibrium map
`(x, y) -> ( x (1 - 1/(2 r^3)), y (1 + 1/r^3) )`.

`numerics/flat_limit.py`: in this universal model the region of minima below the charge is a single
disc (`|x| < 0.342`, `-1.26 < y < -0.794`), the caustic has 3 cusps and no inflection, and no sampled
parameter has more than 4 equilibria or more than one minimum.

The same universal model should govern the corner `a -> 0` (two charges merging) when the third
charge is nearly in line; the corner with a non-zero angle is a one-parameter family
("two charges in a uniform field"). Not yet analysed.

## Plan

1. Prove the universal flat model by hand or by a small rigorous computation (it has no parameters).
2. Charts near `b = 0` in which (A), (B1), (B2) extend analytically to the boundary, with explicit
   remainder bounds; corner chart at `a = 0`.
3. Interval-arithmetic verification of (A), (B1), (B2) on the compact remainder of shape space.
4. Independent review of the lemma and the degree argument; formalise the pure-mathematics part.

## Honest assessment (2026-12-01)

- Numerical evidence for the conjecture and for the tricuspid structure is consistent and broad
  (see `worklog.md`), but it is evidence only.
- The reduction (sections 1-5 of `reformulation.md`) is elementary and I believe it is correct; it
  has not been independently checked.
- Steps 1-3 are the bulk of the work and are not started. The risk is concentrated in the charts
  near degenerate shapes and in the size of the interval computation.
