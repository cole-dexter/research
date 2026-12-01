# Proof outline: three positive Coulomb charges have at most four equilibria

**Status (2026-12-01, later): superseded by the paper draft `paper/maxwell-three-charges.tex`,
which is the authoritative write-up. Corrections relative to this outline (found by internal
review): in Section 4 the points `e_i` are in *negative* cyclic order and the connectedness of `F`
uses a *projective* (Klein-model) automorphism of the disc, not a Mobius map; the verification was
done with `proof/verify2.cpp` in two charts (see `notes/verification-spec.md`), reproduced by the
independent implementation in `replication/`; the base case is done (`proof/base_case.py`).
A referee pass over the paper's hand proofs is pending.**

Throughout: charges `zeta_i > 0` at non-collinear `p_1, p_2, p_3`; `T` the open triangle;
`V = sum zeta_i / r_i`. Sections 1-3 restate `reformulation.md` with the corrections from the
internal review (`review/`).

## 1. Reduction to a planar map

1.1. Every critical point of `V` in `R^3` lies in the plane of the charges and in `T`.
(Off the plane the normal force `z sum zeta_i / r_i^3` is non-zero; outside the closed triangle a
separating line puts all three repulsions in one open half-plane; on a side the third charge gives
an uncancelled normal component.)

1.2. For `x` in `T`: `grad V(x) = 0` iff `[zeta] = Phi(x) := [lambda_i r_i^3]`.

1.3. At `zeta = Phi(x)`, `Hess V(x) = kappa (3M - I)` with `kappa > 0`,
`M = sum lambda_i u_i u_i^T`, `tr M = 1`. Put `m = sum lambda_i u_i^2` (complex notation,
`u_i^2 = e^{2 i phi_i}`). Then the eigenvalues of `M` are `(1 +- |m|)/2`, so with
`G = |m|^2 - 1/9`:

- `G < 0`: nondegenerate local minimum (planar), index `+1`;
- `G > 0`: nondegenerate saddle, index `-1`;
- `G = 0`: degenerate, Hessian of rank exactly 1 (eigenvalues `0` and `kappa`).

`G -> 8/9` at the sides and vertices of `T` (`det M <= sum_{i<j} lambda_i lambda_j`), so
`Sigma = {G = 0}` and `D* = {G < 0}` are relatively compact in `T`.

1.4. (Index count.) For every `zeta` the critical set is finite if it has at most finitely many
points in the closure of `D*` (the rest are nondegenerate saddles in a compact set). The planar
gradient field of `V` has total index `-2` on `T` (three poles of index `+1` on the sphere, or
directly Poincare-Hopf on `T` with the boundary behaviour above). Each critical point has index in
`{-1, 0, +1}` because the Hessian has rank at least 1. Hence

    #critical points = 2 + 2 #{index +1} + #{index 0} + ... <= 2 + 2 #( crit points in closure(D*) ).

So: **if `Phi` is injective on the closure of `D*`, then `V` has at most 4 critical points for
every choice of positive charges** (degenerate cases included).

1.5. `Phi` is a local diffeomorphism exactly where `G != 0`: differentiating
`F(x, zeta) := sum zeta_i u_i / r_i^2 = 0` gives `Hess . dx = A . dzeta` with
`A : zeta -> sum zeta_i u_i / r_i^2` of rank 2 and kernel the line through `zeta`.

## 2. The caustic and its tangent lines

On `Sigma` let `k` be a unit vector spanning `ker (3M - I)`; in complex form `k^2 = -m/|m|`.
Contracting the identity of 1.5 with `k` gives: the tangent line to `C = Phi(Sigma)` at `Phi(x)` is

    { zeta : sum_i L_i zeta_i = 0 },      L_i = (k . u_i) / r_i^2 .

Along `Sigma` (parameter `s`, tangent `tau`): `d Phi(tau)` vanishes iff `tau` is parallel to `k`
(cusp of `C`), i.e. iff `q := k x tau = 0`. Since `L . zeta = 0 = L . zeta'`, the vector `L x L'`
is a multiple `c zeta` of the point of tangency; `C` has an inflection (in any affine chart) iff
`c = 0`.

## 3. From three local conditions to the theorem

Let `B` be the space of labelled oriented triangles modulo similarity (the upper half-plane;
connected and simply connected) and `F = {(triangle, x) : x in Sigma}`.

**Conditions** (all pointwise on `F`):

- (i)   `grad G != 0`;
- (ii)  if `q = 0` then `d/ds angle(k, tau) > 0` (with `tau = rot_90 grad G`);
- (iii) `c != 0`.

**Consequences.**

(a) By (i), `F -> B` is a proper submersion with compact one-dimensional fibres, hence a locally
trivial fibration. `F` is connected (Section 4), `B` is simply connected, so every fibre `Sigma`
is connected: a single smooth closed curve, bounding the disc `closure(D*)`.

(b) By (iii) the direction of the tangent line of `C` is a strictly monotone function of `s`.
By (ii) the zeros of `q` are simple and the angle from `k` to `tau` crosses multiples of `pi`
always in the same direction, so the number of cusps equals `|Delta angle(k, tau)| / pi` over one
circuit. Both this integer and the total rotation of the tangent line (a multiple of `pi`) are
locally constant on `B`, hence constant. The base-case computation (Section 6) gives **three cusps
and total rotation `pi`**.

(c) Parametrise `C` by the direction `theta` of its tangent line (possible by (iii)); then
`C` is `p(theta) = h n + h' n'` with `h` real-analytic, `h(theta + pi) = -h(theta)`, and
`R = h + h''` real-analytic with exactly three zeros per period, all simple (they are the cusps,
by (ii)). The tricuspid lemma (`reformulation.md`, Section 4, with the hypothesis "R vanishes on
no interval", automatic here) shows `C` is a simple closed curve.

(d) Degree argument (`reformulation.md`, Section 5): `Phi` is injective on `closure(D*)`.

(e) By 1.4, at most four critical points. QED (modulo (i)-(iii) and the base case).

## 4. Direction coordinates; the compact domain

Put the equilibrium point at the origin. The data (triangle, point of `T`) modulo similarity is
equivalent to: unit vectors `u_1, u_2, u_3` (from the charges to the point) in positive cyclic
order with gaps in `(0, pi)`, modulo rotation, and a point `lambda` of the open simplex; then
`r_i = s_i / lambda_i` up to a common factor, where `s_i = u_j x u_k > 0`.
In these coordinates `m = sum lambda_i e_i` with `e_i = u_i^2`: the point of the inscribed triangle
`Delta_e = conv(e_1, e_2, e_3)` with barycentric coordinates `lambda`. Hence

    F  =  { (e_1, e_2, e_3; mu) : e_i distinct points of the unit circle, |mu| = 1/3, mu in int Delta_e } / rotations.

Every inscribed triangle occurs (gaps of the `e_i` are `2 pi - 2 g_i` for gaps `g_i` of the `u_i`).
`F` is connected: by a rotation fix `mu = 1/3`; the Mobius automorphism of the disc taking `mu` to
`0` maps inscribed triangles containing `mu` onto inscribed triangles containing `0`, i.e. triples
with all gaps `< pi`, a connected set.

Coordinates: `u_1 = 1`, `u_2 = e^{i g_1}`, `u_3 = e^{i (g_1 + g_2)}`, `mu = e^{i beta}/3`;
`K = closure of {(g_1, g_2, beta) : lambda_i > 0}`, a compact subset of `[0, pi]^2 x [0, 2 pi]`.
Relabelling the charges and reflecting the plane act on `K`; a fundamental domain is
`g_1 >= g_2 >= g_3 = 2 pi - g_1 - g_2`.

**Regular formulas.** With length unit fixed by `kappa_i := 1/r_i = lambda_i s_j s_k / N`,
`N = sum_i lambda_i s_j s_k`, the local expansions in the displacement `v` of the point are

    lambda_i(v) = lambda_i (1 + omega_i x v),    omega_i = (lambda_k s_j u_j - lambda_j s_k u_k)/N,
    d_i(v)/r_i  = u_i + kappa_i v,               e_i(v) = (d_i/|d_i|)^2,     m(v) = sum lambda_i(v) e_i(v),

and with `Lhat_i(v) = (k(v) . d_i/r_i)/|d_i/r_i|^3 = L_i/kappa_i^2`:

    c  =  (positive factor) x  chat,     chat = sum_i s_i^5 lambda_j^4 lambda_k^4 (Lhat_j Lhat_k' - Lhat_k Lhat_j').

All of `G`, `grad G`, `q`, `dq/ds`, `chat` are then analytic functions on a neighbourhood of `K`
(no division by `s_i` or `lambda_i`; `N >= 1/3` numerically on `K`), including the faces of `K`
that correspond to degenerate triangles (`s_i = 0`: flat; `lambda_i = 0`: one charge at infinity).
So (i)-(iii) are sign conditions for explicit analytic functions on the **compact** set `K`.

Floating-point scan of `K` including its boundary (`proof/scan2.py`, 120k-600k points):
`|grad G|` in `[0.34, 0.89]`; `chat < 0` everywhere, `|chat|` in `[5.4e-5, 3.2e-3]`; near zeros of
`q`, `dq . (k . tau) > 0` with normalised value at least 4.0.

## 5. Computer-assisted verification of (i)-(iii) on K

`proof/verify.cpp`: interval arithmetic with outward rounding on IEEE doubles, trigonometric
functions from interval Taylor series, forward-mode derivatives in `(g_1, g_2, beta)` for
mean-value enclosures, second-order Taylor jets in `v`. Adaptive bisection of the fundamental
domain; a box is accepted if it is certified to lie outside `K` (some `lambda_i < 0`), or if
`N > 0`, `|grad G|^2 > 0`, `chat < 0` and (`q != 0` or `dq (k . tau) > 0`) are all certified on it.

Result: see `proof/run*.log` (to be filled in).

## 6. Base case (to do)

For one explicit triangle (equilateral), certify by interval arithmetic along `Sigma`:
`Delta arg(tau) = 2 pi`, `Delta arg(k) = -pi` (so three cusps), and total rotation of the tangent
line of `C` equal to `pi`.

## 7. Things still to check before calling this a proof

- Independent review of Sections 3-4 (fibration/properness argument, connectedness of `F`,
  correctness of the regular formulas and of the claim that the faces of `K` are harmless).
- Independent re-implementation of the verifier (different language/library) on the same boxes.
- The remark in 1.4 on the index count deserves a careful write-up.
- Literature check that the result is new at the time of writing.
