# Progress on blueprint Part C (Laplace kernels, C2–C17)

**Status: all of C2–C17 proved** (33 Lean theorems of the skeleton `Chenciner/Blueprint/Kernels.lean`).
No `sorry`, `admit`, `axiom`, `native_decide` in the new files; `#print axioms` on the final
theorems gives only `propext, Classical.choice, Quot.sound`. No skeleton statement had to be changed.
No shared file was edited.

All new theorems live in the namespace `Chenciner.Kernels`, with the same names and the same
types as in the skeleton (only difference: the unused hypothesis `hL` of `AK_eq`/`BK_eq` is
bound as `_hL`). `Chenciner/Kernels/Statements.lean` is a verbatim copy of the skeleton's 33
statements (namespace `Chenciner.KernelsCheck`), each closed by the corresponding
`Chenciner.Kernels.*` theorem — it certifies that the types match. To discharge the skeleton,
import `Chenciner.Kernels.Bounds` and `Chenciner.Kernels.OneSign` and replace each `sorry` by
`exact Kernels.<name> <hyps>` (or `apply Kernels.<name> <;> assumption`).

## Build

```
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/work/chen-C
LEAN_NUM_THREADS=2 taskset -c 0,1 lake build Chenciner.Kernels.Integrable Chenciner.Kernels.Basic Chenciner.Kernels.Transforms Chenciner.Kernels.SignChange Chenciner.Kernels.Shape Chenciner.Kernels.NegDf Chenciner.Kernels.Bounds Chenciner.Kernels.OneSign Chenciner.Kernels.Statements
```
(`lake build Chenciner.Kernels.Statements` alone builds everything, since it imports all the others.)

## Items

| ID | Skeleton name(s) | Status | File (`Chenciner/Kernels/`) |
|----|------------------|--------|------|
| C2 | `pA_le_pB` | proved | `Basic.lean` |
| C3 | `pA_mul_pB_antitone` | proved (via `e^s + e^{-s} ≥ 2 + s²`, `two_add_sq_le_exp_add`) | `Basic.lean` |
| C4 | `wL_bounds`, `wL_div_antitone` | proved (`tanh_pos`, `tanh_le_self`, `tanh_div_antitone`) | `Basic.lean` |
| C5 | `pA_pB_bounds` | proved | `Basic.lean` |
| C6 | `laplace_integrable` | proved | `Integrable.lean` |
| C7 | `laplace_pow`, `laplace_pA`, `laplace_pB`, `laplace_s_pA`, `laplace_s_pB`, `laplace_s_pA_eq_cfun`, `laplace_s_pf` | proved | `Transforms.lean` |
| C8 | `one_sign_change` | proved (crossing point = `sInf {s > 0 | ψ s < 0}`; the case `sInf = 0` gives `ψ = 0` a.e.) | `SignChange.lean` |
| C9 | `laplace_shape`, `AK_shape`, `BK_shape`, `gK_shape`, `gInf_sub_gK_shape` | proved | `Shape.lean` |
| C10 | `fK_shape` | proved (C8 via `key_sign`, `fK_comb`) | `OneSign.lean` |
| C11 | `negDfInf_shape` | proved (explicit `negDfInf'`, `negDfInf''` with `HasDerivAt`) | `NegDf.lean` |
| C12 | `AK_le_BK` | proved | `Bounds.lean` |
| C13 | `cfun_mul_BK_le_AK` | proved (C8 via `key_sign`) | `OneSign.lean` |
| C14 | `kernel_bounds`, `summable_gK`, `summable_fK`, `summable_gInf` | proved | `Bounds.lean` |
| C15 | `tsum_AK_add_BK`, `tsum_fK_add_gK` | proved | `Bounds.lean` |
| C16 | `UK_one_bounds`, `one_le_DK` | proved (`one_le_DK` via `integral_one_sub_wL : ∫_0^∞ (1 - w) = 2 log 2 / L`, FTC on `-(2/L) log(1 + e^{-Ls})`) | `Bounds.lean` |
| C17 | `AK_eq`, `BK_eq` | proved | `Bounds.lean` |

## New files (1487 lines)

* `Chenciner/Kernels/Integrable.lean` — C6; the class `Good` (continuous + polynomially bounded
  densities, closed under `add/sub/mul/const_mul/neg/pow`), `Good.integrable`, and linearity /
  monotonicity / shift of `laplace` (`laplace_add`, `laplace_sub`, `laplace_const_mul`,
  `laplace_mono`, `laplace_nonneg`, `laplace_congr`, `laplace_shift`).
* `Chenciner/Kernels/Basic.lean` — C2–C5; tactic macro `pi_ring`; `hasDerivAt_pA`, `hasDerivAt_pB`.
* `Chenciner/Kernels/Transforms.lean` — C7; `mexp`, `laplace_mexp`, `laplace_three`, `good_pA`,
  `good_pB`, `good_wL`.
* `Chenciner/Kernels/SignChange.lean` — C8 (depends on Mathlib only).
* `Chenciner/Kernels/Shape.lean` — C9; `gK_eq_laplace`, `fK_eq_laplace`, `gInf_eq_laplace`.
* `Chenciner/Kernels/NegDf.lean` — C11.
* `Chenciner/Kernels/Bounds.lean` — C12, C14, C15, C16, C17.
* `Chenciner/Kernels/OneSign.lean` — C13, C10.
* `Chenciner/Kernels/Statements.lean` — statement-matching certificate (see above).

Possibly useful by-products for Parts D–G: `Good`/`laplace_*` toolkit, `integral_one_sub_wL`
(this is the integral needed in D5), `one_sub_tanh`, `summable_AK`, `summable_BK` (general
lattice step `d`), `AK_le_AInf`, `BK_le_BInf`, `kK_le`, `UK_le`, `kK_nonneg`, `UK_nonneg`.
