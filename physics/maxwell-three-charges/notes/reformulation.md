# Reformulation and the tricuspid lemma

Notation: charges `zeta_i > 0` at non-collinear `p_1, p_2, p_3` in the plane; `T` the open
triangle; `V_zeta(x) = sum_i zeta_i / r_i`, `r_i = |x - p_i|`, `u_i = (x - p_i)/r_i`;
`lambda_i(x)` the barycentric coordinates of `x`.

Known facts used: every critical point of `V_zeta` in R^3 lies in the plane of the charges and in
`T`; the number of nondegenerate critical points is `2 m0 + 2` with `m0` the number of planar local
minima (Gabrielov-Novikov-Shapiro).

## 1. The equilibrium map

`grad V_zeta(x) = - sum_i (zeta_i / r_i^2) u_i`. For `x` in `T`, the vectors `p_i - x` satisfy
`sum_i lambda_i (p_i - x) = 0`, i.e. `sum_i lambda_i r_i u_i = 0`, and any two of the `u_i` are
linearly independent, so the kernel of `(c_1, c_2, c_3) -> sum c_i u_i` is spanned by
`(lambda_i r_i)`. Hence

    grad V_zeta(x) = 0   <=>   zeta_i / r_i^2 = k lambda_i r_i   <=>   zeta ~ (lambda_i r_i^3).

Define `Phi : T -> P = {[zeta] : zeta_i > 0}`, `Phi(x) = [lambda_1 r_1^3 : lambda_2 r_2^3 : lambda_3 r_3^3]`.
The equilibria of `V_zeta` are the fibre `Phi^{-1}([zeta])`. (Equivalently, by Lami's theorem,
`zeta_i ~ r_i^2 sin(theta_jk)`, `theta_jk` the angle subtended at `x` by the side `p_j p_k`.)

## 2. The Hessian at an equilibrium

`Hess (1/r_i) = (3 u_i u_i^T - I) / r_i^3` in the plane. With `zeta_i = k lambda_i r_i^3`:

    Hess V_zeta(x) = k sum_i lambda_i (3 u_i u_i^T - I) = k (3M - I),   M = sum_i lambda_i u_i u_i^T.

`M` is symmetric positive semidefinite with `tr M = 1`; its eigenvalues are `mu, 1 - mu`, so the
Hessian eigenvalues are `k(3 mu - 1)` and `k(2 - 3 mu)`. Therefore

- `x` is a nondegenerate local minimum of `V_Phi(x)` iff `1/3 < mu < 2/3` iff `det M > 2/9`;
- `x` is a saddle iff `det M < 2/9`; degenerate iff `det M = 2/9`.

Expanding, `det M = sum_{i<j} lambda_i lambda_j sin^2(theta_ij)`.

Define `D* = {x in T : det M(x) > 2/9}` and the fold curve `Sigma = {det M = 2/9}`.
`D*` depends only on the shape of the triangle. (Check: equilateral triangle, centroid:
`3 * (1/9) * (3/4) = 1/4 > 2/9`.) On the sides of `T`, `det M = 0`, so `Sigma` stays inside `T`.

## 3. Equivalence

`V_zeta` has `m0` local minima iff `[zeta]` has `m0` preimages in `D*`. So:

> **Maxwell's bound 4 holds for the triangle `p_1 p_2 p_3` and all positive charges
> iff `Phi` restricted to `D*` is injective.**

The Jacobian of `Phi` has constant sign on `D*` (it is a local diffeomorphism there) and vanishes
exactly on `Sigma`.

## 4. Tricuspid lemma

**Lemma.** Let `C` be a closed plane curve parametrised by the direction `theta` in `R/pi Z` of its
tangent line, `p(theta) = h(theta) n(theta) + h'(theta) n'(theta)` with `n = (cos, sin)` and
`h(theta + pi) = -h(theta)` of class `C^2`. Suppose `R = h + h''` has exactly three sign changes
per period `pi`. Then `p` is injective on `[0, pi)`.

*Proof.* Suppose `p(t1) = p(t2)` with `t1 < t2 < t1 + pi`. Translate so that this point is the
origin; then `h` and `h'` vanish at `t1` and `t2`, and also at `t1 + pi` by antiperiodicity.
On `[t1, t2]`, `h(t) = int_{t1}^{t} sin(t - s) R(s) ds`, so `h(t2) = h'(t2) = 0` says that `R` is
`L^2`-orthogonal on `[t1, t2]` to `sin(t2 - s)` and `cos(t2 - s)`, hence to every `sin(s + c)`.
The interval has length `< pi`, so for any point `s0` in it (or for no point) there is a `c` such
that `sin(s + c)` changes sign exactly at `s0` (or nowhere) on the interval. If `R` had at most one
sign change on `(t1, t2)`, choosing `c` accordingly would make `R(s) sin(s + c)` of one sign and not
identically zero, contradicting orthogonality. So `R` has at least two sign changes in `(t1, t2)`.
The same argument on `[t2, t1 + pi]` (length `< pi`) gives at least two more. That is at least four
sign changes in one period; contradiction. QED

A closed front with exactly three (semicubical) cusps, no inflection, and total tangent-line
rotation `pi` is of this form (cusps are the sign changes of the radius of curvature `R`).

## 5. From a simple caustic to injectivity

Suppose (A) the closure of `D*` is a closed disc with boundary the smooth closed curve `Sigma`, and
(B) `Phi` restricted to `Sigma` is injective, with image the simple closed curve `C`. Then
`Phi(int D*)` is open and connected, and its boundary is contained in `C`. If an interior point were
mapped onto `C` or outside it, openness and connectedness would force `Phi(int D*)` to contain the
whole unbounded component of the complement of `C`, contradicting compactness. So
`Phi : int D* -> Int(C)` is a proper local homeomorphism onto a simply connected domain, hence a
homeomorphism. Therefore `Phi` is injective on the closure of `D*`.

## 6. What must be proved

For every triangle shape:

- (A) `D*` is a disc; `grad(det M)` does not vanish on `Sigma`.
- (B1) the caustic has exactly three cusps, each nondegenerate;
- (B2) the caustic has no inflection (projectively invariant: `det(zeta, zeta', zeta'') != 0`
  along `Sigma` away from the cusps);
- (B3) the total tangent rotation is `pi` (a homotopy invariant once (B1), (B2) hold on a connected
  family; verify at one shape).

Shape space is non-compact (flat triangles), so a separate asymptotic analysis is needed there.
