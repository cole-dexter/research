# Maxwell's three-charge conjecture

**Status (2026-12-01, final for now): NOT NEW. A web-wide search (after our work was done) found
that this problem had been resolved several times in 2026 before us:**

- S. Kintali, *A Sharp Maxwell Bound for Three Point Charges* (1 Aug 2026,
  https://shivakintali.github.io/papers/Maxwell3.pdf): bound 4, arbitrary signs, finite critical set;
  essentially the same route as ours, with exact polynomial certificates.
- Mishra and Senthilkumar, *Maxwell's problem for three point charges* (Zenodo, 26 Oct 2026,
  https://zenodo.org/records/23655763): bound 4 for same-sign charges and **every exponent alpha > 0**,
  by an elementary convexity argument; mixed signs for alpha in [1/4, 2].
- Henriksson (Zenodo, 21 Nov 2026, https://zenodo.org/records/24415492) and Mattioni (Nov 2026,
  repository archived as "not new"): further independent Coulomb proofs.
- **A complete Lean proof** of the DeepMind formal-conjectures statement
  `Arxiv.2607.27197.maxwell_conjecture.variants.three_charges` is on Left to Solve
  (lefttosolve2/open-math-agents PR 4126 and related, confirmed 28 Nov 2026).

Our literature check before starting covered arXiv only and missed all of these. What this folder
contains is therefore one more independent derivation and computer-assisted verification of the
positive-charge Coulomb case (`paper/` draft, `proof/verify2.cpp`, `replication/`, three internal
reviews), plus an exploration of general exponents (`notes/alpha-extension.md`). The paper draft was
written before we knew of the prior work; its novelty claims are wrong and it must not be circulated.
The Lean subproject (`lean/`) was stopped when we learned that a full formalisation already exists.

Authors: Cole Dexter and Fable 5.2.

## The problem

J. C. Maxwell, *A Treatise on Electricity and Magnetism* (1873), §113, asserted that the
electrostatic field of `n` point charges has at most `(n-1)^2` equilibrium points.

- The general bound is false: Arathoon, Ball and Kvalheim (arXiv:2607.27197, July 2026) exhibit
  five positive charges with at least 24 nondegenerate equilibria (the bound would be 16).
- The first nontrivial case, **three positive charges, at most 4 equilibria**, has earlier solutions listed above. The following bounds predate those solutions.
  - Proved for three equal charges: Y.-L. Tsai, Physica D 309 (2015).
  - Upper bound 12: Gabrielov, Novikov, Shapiro, Proc. LMS 95 (2007).
  - Upper bound 6: Gabrielov, Novikov, Novikov, Shapiro, arXiv:2607.28785 (30 July 2026). They note
    that the number of nondegenerate equilibria is `2 m0 + 2`, where `m0` is the number of planar
    local minima, so the conjecture is equivalent to `m0 <= 1`.

Target statement (Coulomb potential in R^3, hence in any R^n, n >= 2):

> For three positive point charges `zeta_1, zeta_2, zeta_3` at non-collinear points `p_1, p_2, p_3`,
> the potential `V(x) = sum_i zeta_i / |x - p_i|` has at most 4 critical points.

## Why this problem was selected

See `notes/selection.md` for the survey of candidates (2026-12-01) and the reasons.

## Reformulation used here (`notes/reformulation.md`)

All equilibria lie in the open triangle `T`. For `x` in `T` with barycentric coordinates
`lambda_i` and distances `r_i = |x - p_i|`:

1. `grad V_zeta(x) = 0` if and only if `zeta_i` is proportional to `lambda_i r_i^3`.
   So `Phi(x) = [lambda_1 r_1^3 : lambda_2 r_2^3 : lambda_3 r_3^3]` maps `T` to the charge simplex
   and the equilibria of `V_zeta` are exactly the fibre `Phi^{-1}(zeta)`.
2. At `zeta = Phi(x)` the planar Hessian of `V_zeta` at `x` is a positive multiple of `3M - I`,
   where `M = sum_i lambda_i u_i u_i^T` and `u_i` is the unit vector from `p_i` to `x`.
   Since `tr M = 1`, `x` is a local minimum exactly when
   `det M = sum_{i<j} lambda_i lambda_j sin^2(theta_ij) > 2/9`
   (`theta_ij` = angle subtended at `x` by the side `p_i p_j`).
3. Hence, with `D* = { x in T : det M > 2/9 }` (a region depending only on the triangle's shape):

   **Maxwell's bound 4 for the triangle `p_1 p_2 p_3` holds for all charges if and only if
   `Phi` is injective on `D*`.**

This removes the two charge parameters: what remains is a two-parameter family (triangle shapes)
of planar maps.

## Proof strategy under test (`notes/strategy.md`)

Let `Sigma = boundary of D*` (the fold curve) and `C = Phi(Sigma)` (the caustic: the curve in the
charge simplex across which the number of equilibria changes).

- (A) `D*` is a topological disc with smooth boundary `Sigma`.
- (B) `C` has exactly three cusps and no inflection points, and its tangent line turns by a total of `pi`.
- (C) Lemma (tricuspid hedgehog): a closed front with exactly three cusps, no inflections and total
  tangent turning `pi` has no self-intersection. Then a degree argument gives injectivity of `Phi` on `D*`.

(A) and (B) are local conditions along a one-dimensional curve for each shape, so over all shapes
they form a three-dimensional verification problem, suited to interval arithmetic, plus an
asymptotic analysis of degenerate (flat) triangles.

**Current evidence (numerical, not rigorous):** see `notes/worklog.md`.

## Layout

- `numerics/` exploration code (floating point; nothing here is a proof)
- `notes/` selection memo, reformulation, strategy, work log
- `refs/` bibliography
