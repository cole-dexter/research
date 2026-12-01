# Progress on blueprint Part D, analytic core (D1–D5)

All five items are fully proved (no `sorry`, `admit`, `axiom`, `native_decide`; `#print axioms`
gives only `propext, Classical.choice, Quot.sound`). The statements are IDENTICAL to those of
`Chenciner/Blueprint/Balance.lean`; no statement had to be corrected. The new theorems live in the
namespace `Chenciner.Period` (same base names as the skeleton, to avoid a name clash).
`Chenciner/Period/Check.lean` restates the five skeleton statements verbatim and closes each by
`exact`.

| Item | Skeleton name | Status | File | Name |
|------|---------------|--------|------|------|
| D1 | `hasSum_csc` | proved | `Chenciner/Period/Csc.lean` | `Chenciner.Period.hasSum_csc` (complex form: `hasSum_csc_complex`) |
| D2 | `integral_csc` | proved | `Chenciner/Period/IntegralCsc.lean` | `Chenciner.Period.integral_csc` |
| D3 | `hasSum_kK_period` | proved | `Chenciner/Period/Periodised.lean` | `Chenciner.Period.hasSum_kK_period` |
| D4 | `hasSum_UK_period` | proved | `Chenciner/Period/Derivative.lean` | `Chenciner.Period.hasSum_UK_period` |
| D5 | `hasSum_kK_self` | proved | `Chenciner/Period/SelfImages.lean` | `Chenciner.Period.hasSum_kK_self` |

## New files (750 lines)

* `Chenciner/Period/Csc.lean` — D1 from `cot_series_rep'`/`summable_cotTerm`, even/odd splitting
  (`HasSum.even_add_odd`), `cot(y/2) - cot y = 1/sin y`.
* `Chenciner/Period/Basic.lean` — shared tools (self-contained replacements for the parts of
  C4/C6 that are needed): `integrableOn_one_add_mul_exp`, `integrableOn_of_bound` (majorant
  `C(1+s)e^{-sa}`), `wL_eq` (`tanh(Ls/2) = (1-e^{-Ls})/(1+e^{-Ls})`), `continuous_wL`,
  `wL_nonneg`, `wL_le`, `wL_div`, and the key lemma
  `hasSum_laplace_shift`: if `|ψ(s)| ≤ (1+s)(1-e^{-Ls})` then
  `∑_m laplace ψ (a + mL) = ∫ ψ(s) e^{-sa}/(1-e^{-Ls}) ds`
  (`hasSum_integral_of_dominated_convergence`, geometric majorant).
* `Chenciner/Period/IntegralCsc.lean` — D2: alternating expansion inside the integral
  (`tendsto_integral_of_dominated_convergence`, partial sums bounded by 2), term-by-term integrals
  (`integral_partial`), algebraic identification with the partial sums of D1 (`partial_eq`).
* `Chenciner/Period/SelfImages.lean` — D5, with `integral_exp_div_one_add_exp`:
  `∫_0^∞ e^{-Ls}/(1+e^{-Ls}) ds = log 2 / L` (useful for C16, pitfall (iv) of §C).
* `Chenciner/Period/Periodised.lean` — D3 from `hasSum_laplace_shift` and D2.
* `Chenciner/Period/Derivative.lean` — D4: `hasDerivAt_hper` (`h_L' = -hperD`),
  `integral_deriv_csc` (differentiation of D2 under the integral,
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`), then `hasSum_laplace_shift` for `s·w(s)`.
* `Chenciner/Period/Check.lean` — the five skeleton statements closed by `exact`.

No shared file was edited (the new files are not yet imported by `Chenciner.lean`; they import
only `Chenciner.Defs` and Mathlib).

## Build

```
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/work/chen-D
LEAN_NUM_THREADS=2 taskset -c 2,3 lake build Chenciner.Period.Check
```
(this builds all seven files; each file is also its own target, e.g.
`lake build Chenciner.Period.Derivative`).

## To discharge the skeleton

In `Chenciner/Blueprint/Balance.lean` add `import Chenciner.Period.Check` (or the five files) and
replace the `sorry`s of D1–D5 by `exact Period.hasSum_csc hx`, `exact Period.integral_csc hL ht htL`,
`exact Period.hasSum_kK_period hL ht htL`, `exact Period.hasSum_UK_period hL ht htL`,
`exact Period.hasSum_kK_self hL`.
