# Work log

## 2026-12-01

All results below are floating-point experiments, not proofs.

1. **Random survey, Coulomb case** (`numerics/count_equilibria.py`): 600,000 random configurations
   (triangle shapes including flat ones, charge ratios 10^-3..10^3). Counts found: 2 (599,589),
   4 (153), plus 258 samples where the root finder missed a point at extreme parameters. Never 6.
2. **Exponent sweep** (`numerics/alpha_probe.py`, potential `r^(-2 alpha)`): for `alpha` in
   `[10^-1.5, 10]` never more than 4 equilibria and never two minima. For `alpha > 10` the finder
   reports spurious extra points (gradient underflow); no sample has two minima.
3. **Reformulation** (`notes/reformulation.md`): equilibria are the fibres of
   `Phi(x) = [lambda_i r_i^3]`; minima are the points of `D* = {det M > 2/9}`; the conjecture is
   equivalent to injectivity of `Phi` on `D*`.
4. **Targeted search** (`numerics/targeted_search.py`): sample a shape and a point of `D*`, set
   `zeta = Phi(x)` (so a minimum exists by construction), count equilibria. 5,248 samples in `D*`:
   all have exactly 4 equilibria and one minimum after re-running the 126 initial anomalies with a
   finer start grid (2 ultra-flat cases remain unresolved numerically).
5. **A tempting false lead**: the region `{det Hess V_zeta > 0}` for *fixed* charges is not always
   convex or connected (`numerics/convex_region.py`), so "V is convex on a convex region" does not
   work directly.
6. **Caustic structure** (`numerics/caustic.py`, `hedgehog_check.py`, `inflection_check.py`):
   for 133 of 133 shapes with height `b > 0.016` (longest side 1) the fold curve is a single closed
   curve, star-shaped about its centroid, and its image has exactly 3 cusps, no inflection
   (projective test `det(zeta, zeta', zeta'')`), total tangent rotation `pi`. Early coarse runs
   suggested 1 or 5 cusps for flat shapes; high-resolution recomputation shows 3 (resolution artefact).
   For `b < 0.016` double precision in the simplex chart is insufficient; needs rescaled coordinates.
7. **Tricuspid lemma** proved by hand (`notes/reformulation.md`, section 4).

8. **Universal flat limit** (`numerics/flat_limit.py`): one disc of minima below the charge, caustic
   with 3 cusps and no inflection, at most 4 equilibria in 4,000 sampled parameters.
9. **Dual-curve test** (`numerics/dual_check.py`): tangent lines `L_i = cos(phi_i - psi)/r_i^2`;
   `N = det(L, L', l)` has constant sign around the fold curve in 126 of 126 shapes that the tracer
   resolved (`b > 0.002`), and the kernel angle `psi` winds by `-pi` (three cusps). `|N|` becomes
   relatively small for flat shapes in this chart; the flat regime needs its own rescaled chart.
   Shapes with `b < 0.002` are not resolved by the current tracer.

### Next

- Flat-triangle limit: rescale `x = p_3 + b (xi, eta - 1)`; limiting region
  `xi^2 < (1 - eta)^2 (9 eta (1 - eta)/2 - 1)`; derive the limiting map and check (A), (B) there.
- Corner of shape space where two charges merge.
- Rigorous interval-arithmetic verification of (A), (B1), (B2) over the compact part of shape space.
- Independent check of the lemma and of the degree argument; then formalisation.

## 2026-12-01 (later)

10. **Internal adversarial review** of the reduction (`review/`): no fatal error. Fixes adopted in
    `notes/proof-outline.md`: equivalence stated on the closure of `D*` with an index count that
    covers degenerate equilibria; tricuspid lemma needs "R vanishes on no interval" (automatic for
    analytic data) and total rotation `pi` is indispensable; `k` is only a line field (`m` winds
    `-1` along the fold curve).
11. **Direction coordinates** (`notes/proof-outline.md`, Section 4): the set of pairs (triangle
    shape, fold point) is a compact domain `K` after closure, and all three conditions are sign
    conditions for functions that stay analytic on the boundary faces of `K` (degenerate triangles).
    Float scans (`proof/scan2.py`) show uniform margins on all of `K`.
12. **Verifier** `proof/verify.cpp` written (outward-rounded interval arithmetic, own sin/cos,
    AD mean-value forms). First full run started.
13. **Base case** `proof/base_case.py` (Arb ball arithmetic, 1,496 sector boxes): for the
    equilateral triangle `Delta arg(tau) = 2 pi`, `Delta arg(k) = -pi`, `Delta arg(n) = -pi`,
    i.e. three cusps and total tangent-line rotation `pi`. Certified.
