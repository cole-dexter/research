# Extension to the potentials `sum zeta_i r_i^(-2 alpha)` (exploration, 2026-12-01)

**Status: numerical exploration only. Nothing here is proved.** Novelty of the target statements is
being checked (web-wide, not only arXiv).

Known: Gabrielov-Novikov-Shapiro (2007) bound 12 and Gabrielov-Novikov-Novikov-Shapiro (2026) bound 6
for three positive charges and every `alpha > 0`; Kintali (Aug 2026) bound 4 for `alpha = 1/2`.

## Set-up (same reduction as for Coulomb)

With `t = alpha/(alpha+1)`: equilibria are the fibres of `Phi_alpha(x) = [lambda_i r_i^(2 alpha+2)]`;
the planar Hessian at an equilibrium is a positive multiple of `(2 alpha+2) M - I`; minima are
`D* = {|m| < t}`, fold curve `|m| = t`; tangent lines of the caustic `L_i = (k . u_i)/r_i^(2 alpha+1)`;
`c` has the sign of `sum_i s_i^(4 alpha+3) (lambda_j lambda_k)^(4 alpha+2) (Lhat_j D Lhat_k - Lhat_k D Lhat_j)`,
`Lhat_i = (k . d_i)/rho_i^(alpha+1)`. Code: `alpha/local_alpha.py`.

## Findings (float; `alpha/scan_alpha.py`, `alpha/direct_caustic.py`, `alpha/targeted_alpha.py`)

1. Conditions (i) (regular fold curve) and (ii) (three nondegenerate, consistently oriented cusps)
   hold on the whole domain for every tested `alpha` from 0.001 to 50.
2. Condition (iii) (no inflection of the caustic) holds for `alpha <= 0.70` and **fails for
   `alpha >= 0.75`**; the first failure (about `alpha = 0.71`) occurs on a face `lambda_i = 0` of the
   domain (one charge far away). Direct tracing of the caustic confirms 2, 4 or 6 inflection points for
   `alpha = 1, 2`, still with three cusps and no self-intersection.
3. As `alpha -> 0` the conditions stay uniformly valid after rescaling lengths by `t`
   (`|grad G|/t` in `[1.33, 1.94]`, normalised `chat * t` in about `[-0.48, -0.29]`).
4. Targeted search for two minima (about 200,000 samples with a minimum by construction,
   `alpha` in {0.6, 0.75, 1, 1.5, 2, 3, 5}): none; all resolved samples have exactly 4 equilibria.

## Consequences

- For `0 < alpha <= alpha_0` with `alpha_0` about 0.69 the Coulomb proof should carry over, as a
  four-parameter interval verification (the domain gains the parameter `t in [0, t_0]`, with lengths
  rescaled by `t` so that the limit `t = 0` is regular). This would give the bound 4 on that range.
- For `alpha > 0.71` the tricuspid lemma does not apply (the caustic is not a hedgehog). The
  conjecture still looks true; a different argument for the simplicity of the caustic is needed.
  Note that the Newtonian potential of `R^d` is `alpha = (d-2)/2`, so `d >= 4` is in this range.
