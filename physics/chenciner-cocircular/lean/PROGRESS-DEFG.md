# Progress on blueprint Parts D (D6'–D10), E (E1), F (F1', F4–F6), G (G1, G3)

**Status: all assigned items are fully proved.** No `sorry`, `admit`, `axiom`, `native_decide`
in the new files; `#print axioms` on each of the 20 final theorems gives only
`propext, Classical.choice, Quot.sound`. **No skeleton statement had to be changed** (types are
identical; each part has a `Check.lean` that copies the skeleton statements verbatim and closes
them by `exact`). No shared file was edited; the new files import only `Chenciner.Lift`,
`Chenciner.Kernels.*`, `Chenciner.Period.*`, `Chenciner.Quadrature.*` and Mathlib (never the
`Blueprint/` skeleton), and are not yet imported by `Chenciner.lean`.

## Build

```
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/work/chen-C
LEAN_NUM_THREADS=2 taskset -c 0,1 lake build Chenciner.Balance.Check Chenciner.Mixed.Check Chenciner.Equality.Check
```
(builds all eight new files; each file is also its own target, e.g.
`lake build Chenciner.Balance.Rows`).

## Items

The new theorems carry the skeleton's base names in the namespaces `Chenciner.Bal`,
`Chenciner.Mix`, `Chenciner.Eq`, with the configuration as an explicit argument
(`Bal.balance_AB c` instead of `c.balance_AB`).

| ID | Skeleton name | Status | File | Name |
|----|---------------|--------|------|------|
| D6' | `NormCfg.summable_left` (both sides) | proved | `Balance/Sums.lean` | `Bal.summable_left` |
| D7 | `NormCfg.radial_row_zero` | proved | `Balance/Rows.lean` | `Bal.radial_row_zero` |
| D7 | `NormCfg.radial_row_one` | proved | `Balance/Rows.lean` | `Bal.radial_row_one` |
| D8 | `NormCfg.balance_C` | proved | `Balance/Rows.lean` | `Bal.balance_C` |
| D9 | `NormCfg.torque_zero` | proved | `Balance/Rows.lean` | `Bal.torque_zero` |
| D9 | `NormCfg.torque_one` | proved | `Balance/Rows.lean` | `Bal.torque_one` |
| D10 | `NormCfg.balance_AB` | proved | `Balance/Rows.lean` | `Bal.balance_AB` |
| D10 | `NormCfg.balance_BA` | proved | `Balance/Rows.lean` | `Bal.balance_BA` |
| E1 | `NormCfg.Rsum_AK_ge` | proved | `Mixed/Exterior.lean` | `Mix.Rsum_AK_ge` |
| E1 | `NormCfg.Lsum_AK_le` | proved | `Mixed/Exterior.lean` | `Mix.Lsum_AK_le` |
| E1 | `NormCfg.Lsum_AK_nonneg` | proved | `Mixed/Exterior.lean` | `Mix.Lsum_AK_nonneg` |
| F1' | `NormCfg.Lsum_fK` | proved | `Mixed/Exterior.lean` | `Mix.Lsum_fK` |
| F1' | `NormCfg.Rsum_gK` | proved | `Mixed/Exterior.lean` | `Mix.Rsum_gK` |
| F4 | `convexOn_mul_gInf` | proved | `Mixed/Gamma.lean` | `Mix.convexOn_mul_gInf` |
| F5 | `gamma_chord` | proved | `Mixed/Gamma.lean` | `Mix.gamma_chord` |
| F6 | `gamma_endpoint` | proved | `Mixed/Gamma.lean` | `Mix.gamma_endpoint` |
| G1a | `NormCfg.expSum_le` | proved | `Equality/ExpSum.lean` | `Eq.expSum_le` |
| G1b | `NormCfg.Lsum_AK_eq_integral` | proved | `Equality/ExpSum.lean` | `Eq.Lsum_AK_eq_integral` |
| G1c | `tsum_AK_eq_integral` | proved | `Equality/ExpSum.lean` | `Eq.tsum_AK_eq_integral` |
| G3 | `NormCfg.expSum_eq` | proved | `Equality/ExpSum.lean` | `Eq.expSum_eq` |

In addition the derived item G2 (`Lsum_AK_le_tsum`, `Rsum_BK_le_tsum`, `Lsum_AK_eq`) is re-derived
sorry-free in `Equality/ExpSum.lean` (`Eq.Lsum_AK_eq` etc.), because G3 needs it and the
skeleton's copy depends on `sorry`. The other "D" items (E2, E3, F1, F2, F3, F7, G6) still live
only in the skeleton; their proofs there go through unchanged once the `sorry`s are replaced.

## New files (1205 lines)

* `Chenciner/Balance/Sums.lean` (229) — the decay class `Bal.Dec b K` (`|K t| ≤ C/t²` for
  `t ≥ b`; closed under `add/sub/neg/const_mul/div_const/shift`; `dec_kK`, `dec_UK`, `dec_AK`,
  `dec_BK`); lower bounds `leftT_lower`, `rightT_lower` (`t ≥ b(m+1)/2`); D6' (`summable_L`,
  `summable_R`, `summable_left`); linearity (`Lsum_sub`, `Rsum_sub`, `Lsum_div_const`,
  `Lsum_congr`, …); row decomposition `Lsum_rows`, `Rsum_rows`
  (`Lsum K = ∑ j, q j * ∑' m, K (leftT (j, m))`).
* `Chenciner/Balance/Rows.lean` (369) — D7–D10. One generic pair `row_zero_gen`, `row_one_gen`
  for a kernel `K ∈ Dec` with a periodisation identity
  `∑_m [K(t+mL) + σ K((m+1)L-t)] = H(t)` on `(0, L)`; instantiated with `σ = 1, K = k` (D3, D5)
  for the radial rows and `σ = -1, K = U` (D4) for the torques. The trigonometric rows of
  `NormCfg` are rewritten as `radial_i0`, `radial_i1`, `tangential_i0`, `tangential_i1`.
* `Chenciner/Balance/Check.lean` (54) — certificate for D6'–D10.
* `Chenciner/Mixed/Exterior.lean` (56) — E1, F1'.
* `Chenciner/Mixed/Gamma.lean` (148) — F4 (explicit first and second derivatives `ug'`, `ug''`
  of `u g(u)`; numerator `9u³+24u²+16u+4`), F5 (termwise convexity, then `tsum`), F6 (split at 8,
  `tail_cubes'`, `endpoint_rational`).
* `Chenciner/Mixed/Check.lean` (49) — certificate for E1, F1', F4–F6.
* `Chenciner/Equality/ExpSum.lean` (261) — generic Tonelli `tsum_laplace`, the geometric sum
  `tsum_exp_lattice`, `tsum_exp_left` (`∑ q e^{-s t} = P(s)/(e^{sL}-1)` for the left source),
  G1a–c, G2, and G3 (integrand `w p_A (1/(e^s-1) - P/(e^{sL}-1))` is `≥ 0`, continuous,
  integrable — majorant `e^{-s}` from `p_A ≤ 1 - e^{-s}` — with zero integral, hence zero on
  `(0, ∞)` by `Measure.eqOn_open_of_ae_eq`).
* `Chenciner/Equality/Check.lean` (39) — certificate for G1, G2, G3.

## To discharge the skeleton

Import `Chenciner.Balance.Check` in `Blueprint/Balance.lean`, `Chenciner.Mixed.Check` in
`Blueprint/Mixed.lean`, `Chenciner.Equality.Check` in `Blueprint/Equality.lean`, and replace each
`sorry` by the `exact` line of the corresponding `Check.lean` (e.g. `exact Bal.balance_AB c`,
`exact Mix.gamma_chord hb hb1`, `exact Eq.expSum_eq c hb hs`). The namespaces differ from the
skeleton's, so there is no name clash.

## Remaining in the blueprint (not part of this assignment)

Part A (A6–A12) and G4 (`exp_sum_unique`), G5 (`NormCfg.lattice_of_expSum_eq`).
