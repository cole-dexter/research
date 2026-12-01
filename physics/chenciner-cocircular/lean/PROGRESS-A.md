# Progress on blueprint Part A (A6–A12) and the kernel-free part of Part G

Everything below is fully proved: no `sorry`, `admit`, `axiom`, `native_decide`; `#print axioms`
(at the end of `Chenciner/Equality/Check.lean`) gives only `propext, Classical.choice, Quot.sound`.
All statement TYPES are identical to the skeleton's; **no statement had to be corrected**.
New theorems live in the namespaces `Chenciner.Geom` (Part A) and `Chenciner.EqCase` (Part G), with
the skeleton's base names. No shared file was edited; the new files are not yet imported by
`Chenciner.lean`.

| Item | Skeleton name | Status | File | Name |
|------|---------------|--------|------|------|
| A6 | `main_small` | proved | `Chenciner/Geometry/Basic.lean` | `Geom.main_small` |
| A7 | `isCCC_conj`, `isRegularEqual_conj` | proved | `Geometry/Basic.lean` | `Geom.isCCC_conj`, `Geom.isRegularEqual_conj` |
| A8 | `norm_exp_sub_exp`, `im_exp_mul_conj_exp`, `rows_of_angles` | proved | `Geometry/Basic.lean` | same names in `Geom` |
| A9 | `arcDist`, `arcDist_le_abs`, `arcDist_le_pi`, `arcDist_comm`, `exists_arcDist_lt_pi` | proved | `Geometry/Arc.lean` | same names in `Geom` (+ `arcDist_comm'`, `arcDist_conj`, `arcDist_pos`, `eq_neg_of_arcDist_eq_pi`) |
| A10 | `exists_normCfg` | proved | `Geometry/Normalise.lean` | `Geom.exists_normCfg` (via `Geom.exists_normCfg_oriented`) |
| A11 | `converse` | proved | `Geometry/Converse.lean` | `Geom.converse` |
| A12 | `paperTheorem_of_main` | proved | `Geometry/Converse.lean` | `Geom.paperTheorem_of_main` |
| A13 | `mainTheorem` | proved **conditionally** (hypothesis = G6, or = G3) | `Equality/Assembly.lean` | `EqCase.mainTheorem_of_core`, `EqCase.mainTheorem_of_expSum_eq` |
| G1a | `NormCfg.expSum_le` | proved | `Equality/ExpSumLe.lean` | `EqCase.expSum_le` |
| G4 | `exp_sum_unique` | proved | `Equality/ExpSum.lean` | `EqCase.exp_sum_unique` (+ `finsupp_exp_unique`) |
| G5 | `NormCfg.lattice_of_expSum_eq` | proved | `Equality/ExpSum.lean` | `EqCase.lattice_of_expSum_eq` |
| G1b, G1c, G3 | `Lsum_AK_eq_integral`, `tsum_AK_eq_integral`, `expSum_eq` | not done | – | depend on the Laplace-kernel lemmas of Part C (C6, C1, C4) and on D10 |

After this, `MainTheorem` depends only on G3 (`NormCfg.expSum_eq`, for `n ≥ 3`):
`EqCase.mainTheorem_of_expSum_eq : (∀ n (c : NormCfg n), 3 ≤ n → ∀ s, 0 < s → c.expSum s * (exp s - 1) = exp (s * c.L) - 1) → MainTheorem`.

## Notes

* `arcDist` is a *definition* of the skeleton; `Geom.arcDist` is a copy with the same body
  (`|Complex.arg (b / a)|`). `exists_normCfg` does not mention it. When discharging the skeleton
  either delete the skeleton's `arcDist` in favour of `Geom.arcDist`, or keep it (the two unfold to
  the same term, so the `exact`s typecheck).
* A10 design: `Geom.exists_normCfg_oriented` takes an anchor `i0`, a neighbour `i1` with
  `arg (z i1 / z i0) = δ ∈ (0, π)` and the single separation hypothesis
  `∀ i j, i ≠ j → m i * δ ≤ m i0 * arcDist (z i) (z j)`; it builds the `NormCfg` with
  `θ i = toIcoMod 0 (arg (z i / z i0))`, `x = θ/δ`, `L = 2π/δ`, `q = m / m i0`, `κ = 4 lam / m i0`,
  `w = z i0`, `a = m i0`. The hypothesis is conjugation-invariant (`arcDist_conj`), so
  `exists_normCfg` only chooses the extremal pair (`Finset.exists_max_image` of `m i / d i`,
  `d i = inf'` of arc distances) and conjugates if `arg (z i1 / z i0) < 0`.
  `arcDist_comm` did not need its norm hypotheses (kept for the skeleton's signature).
* A11: `lam = -(m · Re T)`, `T = ∑_{r ≠ 0} (ζ^r - 1)/|ζ^r - 1|³`; `T` is real by `r ↦ -r` on
  `Fin (k+1)`.
* G5: the identity is turned into `a = 0` for the finitely supported
  `a = ∑_i q_i (δ_{x_i+1} - δ_{x_i}) - δ_L + δ_0` (`Finsupp.linearCombination`), i.e.
  `μ(y-1) - μ(y) = [y = L] - [y = 0]`, then the descent described in the blueprint.

## New files (1092 lines)

* `Chenciner/Geometry/Basic.lean` (175) — A6, A7, A8.
* `Chenciner/Geometry/Arc.lean` (114) — A9.
* `Chenciner/Geometry/Converse.lean` (152) — A11, A12.
* `Chenciner/Geometry/Normalise.lean` (197) — A10.
* `Chenciner/Geometry/Check.lean` (90) — skeleton statements of `Blueprint/Geometry.lean`
  verbatim, closed by `exact`.
* `Chenciner/Equality/ExpSum.lean` (218) — G4, G5.
* `Chenciner/Equality/ExpSumLe.lean` (55) — G1a.
* `Chenciner/Equality/Assembly.lean` (46) — conditional A13.
* `Chenciner/Equality/Check.lean` (45) — skeleton statements G1a, G4, G5 verbatim, closed by
  `exact`; `#print axioms`.

## Build

```
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/work/chen-D
LEAN_NUM_THREADS=2 taskset -c 2,3 lake build Chenciner.Geometry.Check Chenciner.Equality.Check
```
(builds all nine files; each is also its own target, e.g. `lake build Chenciner.Geometry.Normalise`).

## To discharge the skeleton

In `Chenciner/Blueprint/Geometry.lean` add `import Chenciner.Geometry.Check` and replace the
`sorry`s by `exact Geom.main_small hn h`, `exact Geom.isCCC_conj h`,
`exact Geom.isRegularEqual_conj h`, `exact Geom.norm_exp_sub_exp α β`,
`exact Geom.im_exp_mul_conj_exp α β`, `exact Geom.rows_of_angles h w hw θ hθ i`,
`exact Geom.arcDist_le_abs ha h`, `exact Geom.arcDist_le_pi a b`, `exact Geom.arcDist_comm ha hb`,
`exact Geom.exists_arcDist_lt_pi hn hz hinj i`, `exact Geom.exists_normCfg hn h`,
`exact Geom.converse`, `exact Geom.paperTheorem_of_main h`.
In `Chenciner/Blueprint/Equality.lean`: `exact EqCase.expSum_le c hs`,
`exact EqCase.exp_sum_unique F a h`, `exact EqCase.lattice_of_expSum_eq c h`.
