# Lean 4 formalisation: rigidity of Newtonian centred co-circular central configurations

**Theorem.** In the planar Newtonian n-body problem, a central configuration of positive masses on
a circle centred at the centre of mass is the regular n-gon with equal masses (Chenciner's
question; Problem 12 of Albouy–Cabral–Santos).

**Status: complete.** `Chenciner.mainTheorem : MainTheorem` is proved in Lean 4 / Mathlib with no
`sorry`; `#print axioms` gives `[propext, Classical.choice, Quot.sound]`. Also proved: the
converse (`Chenciner.converse_holds : Converse`) and the dimensional statement of the preprint
(`Chenciner.paperTheorem : PaperTheorem`). The self-audit is in `AUDIT.md`.

**Credit.** The theorem and its proof are due to the preprint hexagon:2610.00526, *Rigidity of
Newtonian Centered Co-Circular Central Configurations* (24 Oct 2026). Nothing here is a new
mathematical result. This repository is an independent formalisation of that proof by Cole Dexter
and Fable 5.2; it follows the preprint's strategy and departs from its argument in the places
listed below.

## The statement (`Chenciner/Statement.lean`)

```lean
def IsCCC {n : ℕ} (z : Fin n → ℂ) (m : Fin n → ℝ) (lam : ℝ) : Prop :=
  (∀ i, ‖z i‖ = 1) ∧ Function.Injective z ∧ (∀ i, 0 < m i) ∧
    ∀ i, ∑ j ∈ Finset.univ.erase i, ((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i)
      = -(lam : ℂ) * z i

def IsRegularEqual {n : ℕ} (z : Fin n → ℂ) (m : Fin n → ℝ) : Prop :=
  (∀ i j, m i = m j) ∧
    ∃ (w : ℂ) (σ : Equiv.Perm (Fin n)), ‖w‖ = 1 ∧
      ∀ i : Fin n, z (σ i) = w * exp (2 * Real.pi * I * (i : ℂ) / (n : ℂ))

def MainTheorem : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (m : Fin n → ℝ) (lam : ℝ), IsCCC z m lam → IsRegularEqual z m

theorem Chenciner.mainTheorem : MainTheorem          -- Chenciner/Main.lean
```

In words: if distinct points `z_i` of the unit circle carry positive real masses `m_i` and
`∑_{j≠i} m_j (z_j - z_i)/|z_j - z_i|³ = -λ z_i` for all `i` and some real `λ`, then the masses are
equal and the points are a rotation of the `n`-th roots of unity, up to relabelling.

Choices: unit circle centred at `0`, `G = 1`; `lam` universally quantified (hypothesis "for some
`λ`", no sign assumed); every `n` (no bodies for `n = 0`, trivial for `n = 1`, antipodal equal
masses for `n = 2`, the preprint's theorem for `n ≥ 3`); no centre-of-mass hypothesis, because the
equations with centre the centre of the circle force `λ > 0` and `∑ m_i z_i = 0` when `n ≥ 2`
(`lam_pos`, `centred`). `PaperTheorem` is the dimensional statement of the preprint (centre `O`,
radius `R`, constant `G`, `n ≥ 3`, centring assumed). `Converse` holds for every `n`, so the
hypotheses are satisfiable and `(∃ λ, IsCCC z m λ) ↔ IsRegularEqual z m` for positive masses
(`Audit.isCCC_iff`). See `AUDIT.md` §d for the statement review.

## Build and audit

```
export PATH=$HOME/.elan/bin:$PATH
LEAN_NUM_THREADS=4 lake build          # root library; prints the #print axioms lines of Chenciner/Audit.lean
```

From clean (project outputs only): `rm -rf .lake/build/lib/lean/Chenciner* .lake/build/ir/Chenciner*`
first; about one minute on 4 cores once Mathlib is built. To see the axiom check alone, touch
`Chenciner/Audit.lean` and run `lake build Chenciner.Audit`.

Toolchain `leanprover/lean4:v4.33.1`; Mathlib is required by local path (see `lakefile.toml`).
`.lake/packages` must contain built copies of Mathlib's dependencies; `lake-manifest.json` and
`.lake/` are ignored by git.

Rule: nothing imported (transitively) by `Chenciner.lean` contains `sorry`, `admit`, `axiom` or
`native_decide`. `AUDIT.md` records the clean build, the axioms, the textual search and the line
counts (6016 lines of Lean in 45 files).

## Layout

| Path | Content |
|------|---------|
| `Chenciner.lean` | root (imports everything below except the skeleton) |
| `Chenciner/Statement.lean` | `IsCCC`, `IsRegularEqual`, `MainTheorem`, `Converse`, `PaperTheorem` |
| `Chenciner/Main.lean` | **`mainTheorem`, `converse_holds`, `paperTheorem`** |
| `Chenciner/Audit.lean` | `#print axioms`, unfolded statement, satisfiability and non-triviality lemmas |
| `Chenciner/Reduction.lean` | radial/tangential equations, `λ > 0`, automatic centring (A1–A5) |
| `Chenciner/Geometry/` | `n ≤ 2`, conjugation, arc distance, extremal-pair normalisation, converse, dimensional form (A6–A12) |
| `Chenciner/Quadrature/` | Lemma 1 (weighted quadrature), measure-free, and corollaries (B) |
| `Chenciner/Scalar.lean` | rational kernels, `b > 7/10` step, exact rational inequality at `7/10` (S) |
| `Chenciner/Defs.lean`, `Chenciner/Lift.lean` | Laplace kernels, `NormCfg`, separated exterior sources |
| `Chenciner/Kernels/` | Laplace kernels: transforms, shapes, one-sign-change lemma, bounds (C) |
| `Chenciner/Period/` | cosecant series and integral, periodisation of the kernel (D1–D5) |
| `Chenciner/Balance/` | exterior sums, radial and torque rows, balance identities (D6–D10) |
| `Chenciner/Mixed/` | exterior inequalities, convexity and endpoint of `Γ_∞` (E1, F1', F4–F6) |
| `Chenciner/Equality/` | exponential sums, equality case, conditional assembly (G1–G5, A13) |
| `Chenciner/Final/Derived.lean` | `b > 7/10`, mixed inequality, `b = 1`, core theorem (E2, E3, F1–F3, F7, G6) |
| `*/Check.lean`, `Kernels/Statements.lean` | certificates: blueprint statements restated verbatim, closed by `exact` |
| `BLUEPRINT.md` | the proof decomposed into 78 items (statuses there are historical) |
| `PROGRESS-*.md` | notes of the individual parts |
| `Wip.lean`, `Chenciner/Blueprint/` | historical skeleton with `sorry` (separate target `lake build Wip`; **not** imported by the root; superseded) |
| `checks/` | numerical checks of the restructured statements |

## Proof outline (Lean names)

1. `Geom.main_small`: `n ≤ 2`. For `n ≥ 3`, `Geom.exists_normCfg` rescales the configuration
   (possibly after conjugation) to a `NormCfg`: anchor at `0` with mass `1`, nearest neighbour at
   `1` with mass `b ≤ 1`, period `L > 2`, separation property.
2. `Bal.balance_AB`, `Bal.balance_BA`: the two balance identities, from the periodised kernel.
3. `Final.seven_tenths_lt_b`: `b > 7/10`. `Final.b_eq_one`: `b = 1`, from Lemma 1
   (`quadrature_tsum`), the comparison `Final.gamma_compare`, the chord inequality
   `Mix.gamma_chord` and the rational endpoint `Mix.gamma_endpoint`.
4. `Eq.expSum_eq`: at `b = 1` the quadrature bound is an equality, hence
   `P(s)(e^s - 1) = e^{sL} - 1` for all `s > 0`; `EqCase.lattice_of_expSum_eq`: the configuration
   is the unit lattice of period `n` with unit masses.
5. `EqCase.mainTheorem_of_expSum_eq` and `Chenciner.mainTheorem`.

## Where the formal proof departs from the preprint (BLUEPRINT.md §0)

| # | Preprint | Formalisation |
|---|----------|---------------|
| R1 | Theorem 1: `n ≥ 3`, centre of mass `= O` assumed | all `n`, unit circle, `G = 1`, no centring hypothesis (it is derived); `PaperTheorem` recovers the preprint's form |
| R2 | cyclic ordering, gaps, "every gap `< π`" from centring | nearest-neighbour arc distance `|arg(z_j/z_i)|`, no sorting; `L > 2` from `n ≥ 3` and distinctness only |
| R3 | Lemma 1 via the measure representation of a convex function and a tangent extension | closed form for the triangle kernel plus a discrete second-order majorisation; valid for any convex, antitone, nonnegative `φ` on `[d, ∞)`, no measure |
| R4 | Chebyshev's integral inequality for (21)–(22) | the "one sign change" lemma (Lemma 2) applied to `s(p_A - c·p_B)e^{-st}` |
| R5 | signs of `f_L, f_L', f_L''` by differentiating under the integral | the one-sign-change lemma applied to value, first difference and second divided difference of `t ↦ e^{-st}` |
| R6 | strict inequality (23) | the non-strict inequality suffices for `b > 7/10` |
| R7 | §7: `F_L`, `F`, `J_L`, `H`, derivative of `F_L - F`, tail of `∑ f(j)` | `∑ f_L(j)` eliminated first by telescoping; then `Γ_L(b) - Γ_L(1) ≤ Γ_∞(b) - Γ_∞(1)` by Lemma 1 with a lattice source; only `g` enters |
| R8 | constant `E` of (38)–(39) | a different exact rational constant `E'' < 0` (`endpoint_rational`, by `norm_num`); the preprint's `E` and (39) are also verified (`paper_E_value`, `paper_E_bound`) |
| R9 | §8: deficit decomposition, limit `m → ∞`, induction along rays | equality in the quadrature bound ⇒ equality of exponential sums for all `s > 0` ⇒ uniqueness of finite exponential sums ⇒ unit lattice, `L = n` |
| R10 | (14) by a keyhole contour; rows "by absolute summation and differentiation of the image series" | (14) from Mathlib's cotangent series and dominated convergence; the derivative row by differentiation under the integral |

Appendix B of the preprint (conserved cut interaction) is not used by the proof and is not
formalised.
