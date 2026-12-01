# Lean 4 formalisation (in progress): rigidity of Newtonian centred co-circular central configurations

**Theorem.** In the planar Newtonian n-body problem, a central configuration of positive masses on
a circle centred at the centre of mass is the regular n-gon with equal masses (Chenciner's
question; Problem 12 of Albouy–Cabral–Santos).

**Credit.** The theorem and its proof are due to the preprint hexagon:2610.00526, Chih-Yao Wu,
*Rigidity of Newtonian Centered Co-Circular Central Configurations* (24 Oct 2026; written by AI
agents under the author's coordination). Nothing here is a new mathematical result: this
directory is a formalisation of that proof (authors of the formalisation: Cole Dexter and
Fable 5.2), together with some restructurings that make it formalisable (`BLUEPRINT.md`, §0).
**The formalisation is not complete**: the main theorem is *stated*, not proved, in Lean.

## Layout

| Path | Content | `sorry`? |
|------|---------|----------|
| `Chenciner.lean` | root of the sorry-free library | no |
| `Chenciner/Statement.lean` | `IsCCC`, `IsRegularEqual`, `MainTheorem : Prop`, `Converse`, `PaperTheorem` | no |
| `Chenciner/Reduction.lean` | radial/tangential equations, `λ > 0`, automatic centring | no |
| `Chenciner/Quadrature/Triangle.lean` | lattice sum of a triangle kernel and its scaling monotonicities | no |
| `Chenciner/Quadrature/Lemma1.lean` | **Lemma 1 (weighted quadrature), complete, measure-free** | no |
| `Chenciner/Quadrature/Corollaries.lean` | exponential kernel; monotone lattice sums | no |
| `Chenciner/Scalar.lean` | rational kernels, `b > 7/10` step, exact rational inequality at `7/10` | no |
| `Chenciner/Defs.lean` | Laplace kernels, `NormCfg` (normalised lifted configuration) | no (definitions) |
| `Chenciner/Lift.lean` | the exterior sources of a `NormCfg` are separated sources | no |
| `Wip.lean`, `Chenciner/Blueprint/*.lean` | skeleton: remaining lemmas with `sorry`, plus the assembly of `mainTheorem` from them | **yes** |
| `BLUEPRINT.md` | the proof decomposed into 78 items, dependencies, Mathlib names, pitfalls, exact statements | – |
| `checks/` | numerical checks of the restructured statements (the audit's oracles are in `../audit/checks`) | – |

Rule: nothing imported by `Chenciner.lean` contains `sorry`, `admit`, `axiom` or `native_decide`.

## Build

```
export PATH=$HOME/.elan/bin:$PATH
LEAN_NUM_THREADS=2 taskset -c 0,1 lake build        # sorry-free library (default target)
LEAN_NUM_THREADS=2 taskset -c 0,1 lake build Wip    # skeleton (warnings: declaration uses 'sorry')
```

Toolchain `leanprover/lean4:v4.33.1`; Mathlib is required by local path (see `lakefile.toml`).
`.lake/packages` must contain built copies of Mathlib's dependencies (they were copied from
`../../maxwell-three-charges/lean/.lake/packages`); `lake-manifest.json` and `.lake/` are ignored
by git.

## The statement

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
```

Choices: unit circle centred at `0`, `G = 1`; `lam` universally quantified (hypothesis "for some
`λ`"); every `n` (vacuous for `n = 0`, trivial for `n = 1`, elementary for `n = 2`, the paper's
theorem for `n ≥ 3`); no centre-of-mass hypothesis, because the equations force `λ > 0` and
`∑ m_i z_i = 0` when `n ≥ 2` (`lam_pos`, `centred`, proved). `PaperTheorem` is the dimensional
statement of the preprint (centre `O`, radius `R`, constant `G`, `n ≥ 3`, centring assumed).

## Status (see `BLUEPRINT.md` for the item numbers)

P = proved (sorry-free, imported by the root); D = derived in the skeleton from other skeleton
lemmas; S = stated with `sorry`.

| Part | Items | P | D | S |
|------|-------|---|---|---|
| A. statement, reduction, normalisation (§1–2, 9) | 13 | A1–A5 | A13 (`mainTheorem`) | A6–A12 |
| B. Lemma 1, weighted quadrature (§3) | 12 | **B1–B12 (all)** | – | – |
| C. Laplace kernels (§4–6) | 17 | C1 | – | C2–C17 |
| D. periodisation, balance identities (§4, App. A) | 11 | D6 | – | D1–D5, D6', D7–D10 |
| E. `b > 7/10` (§5) | 3 | – | E2, E3 | E1 |
| F. `b = 1` (§6–7) | 8 | – | F1, F2, F3, F7 | F1', F4, F5, F6 |
| G. equality case, conclusion (§8–9) | 6 | – | G2, G6 (`NormCfg.core`) | G1, G3, G4, G5 |
| S. scalar facts | 8 | **S1–S8 (all)** | – | – |
| **Total** | **78** | **27** | **9** | **42** |

Lean declarations: 59 sorry-free theorems in the root library; 85 theorems in the skeleton, of
which 73 are `sorry` and 12 are complete derivations from them (including the final assembly
`Chenciner.mainTheorem : MainTheorem`, which therefore currently depends on `sorryAx`).

Not started (no Lean statement yet): nothing in the main line of the proof; Appendix B of the
preprint (conserved cut interaction) is not used by the proof and is not in the blueprint.
