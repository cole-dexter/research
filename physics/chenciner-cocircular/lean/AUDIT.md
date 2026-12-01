# Self-audit of the formalisation (1 Dec 2026)

Result: `Chenciner.mainTheorem : MainTheorem` is proved, with no `sorry`, from the three standard
axioms of Lean/Mathlib. The theorem and its proof are due to the preprint hexagon:2610.00526; this
audit concerns only the formalisation.

Toolchain `leanprover/lean4:v4.33.1`, Mathlib by local path (see `lakefile.toml`).

## a. Clean build

```
export PATH=$HOME/.elan/bin:$PATH
rm -rf .lake/build/lib/lean/Chenciner* .lake/build/ir/Chenciner*     # project outputs only
LEAN_NUM_THREADS=4 lake build
```

Output: `Build completed successfully (2991 jobs).` — 45 project modules rebuilt (wall time about
1 minute on 4 cores; Mathlib itself was not rebuilt), **0 warnings, 0 errors** in the log.

## b. Axioms

`Chenciner/Audit.lean` (imported by the root) ends with `#print axioms`. Output of the build:

```
'Chenciner.mainTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Chenciner.converse_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Chenciner.paperTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Chenciner.Audit.mainTheorem_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Chenciner.Audit.exists_isCCC' depends on axioms: [propext, Classical.choice, Quot.sound]
'Chenciner.Audit.isCCC_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Chenciner.Audit.not_isRegularEqual_example'' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, no user axiom.

Not done: the `.olean` files were not replayed through an independent kernel (`lean4checker`),
which is not installed here. The check above is the Lean kernel's own, as run by `lake build`.

## c. Escape hatches: textual search

Scope: the 45 `.lean` files in the import closure of `Chenciner.lean` (computed by following
`import Chenciner.*` lines; the list is every `.lean` file of the repository except `Wip.lean`
and `Chenciner/Blueprint/*.lean`).

Substring search (comments included) for
`sorry`, `admit`, `native`, `unsafe`, `implemented_by`, `extern`, `opaque`, `ofReduce`, `decide`,
`instance`, and for declarations `axiom`:

| Hit | Explanation |
|-----|-------------|
| `Chenciner.lean:2` "…is free of `sorry`" | comment |
| `Chenciner/Geometry/Check.lean:7`, `Chenciner/Period/Check.lean:4` "replace each `sorry` by the corresponding `exact`" | comments describing how the old skeleton was to be discharged |
| `Chenciner/Audit.lean:2,92–98`, `Chenciner/Equality/Check.lean:37–45` | the word "axioms" in `#print axioms` commands and a comment |

There is **no other hit**: no `sorry`/`admit` tactic or term, no `axiom` declaration, no
`native_decide`, no `decide` at all, no `unsafe`, `implemented_by`, `@[extern]`, `opaque`,
`Lean.ofReduceBool`, no `instance` declarations.

Other things a reader may want to know about (not escape hatches):

* `Chenciner/Kernels/Basic.lean:16` defines a tactic macro `pi_ring` (`simp only [Pi.*_apply] <;> ring`).
  It only produces ordinary proof terms checked by the kernel.
* `Chenciner/Kernels/Statements.lean:10–12`: three `set_option linter.* false` (linters only).
* No `set_option maxHeartbeats`, no `notation`, `syntax`, `elab`, `attribute`, `#eval`, `run_cmd`.

The skeleton (`Wip.lean`, `Chenciner/Blueprint/*.lean`, 610 lines, 73 `sorry`) is kept as a
historical record. It still builds as the separate target `lake build Wip`, is **not** in the
import closure of the root, and its final assembly has been renamed `mainTheorem_skeleton` so that
the name `Chenciner.mainTheorem` exists only in `Chenciner/Main.lean`.

## d. Statement review

`Chenciner/Statement.lean` was not modified during the assembly. Printed by Lean
(`#print` in `Chenciner/Audit.lean`):

```
def Chenciner.MainTheorem : Prop :=
∀ (n : ℕ) (z : Fin n → ℂ) (m : Fin n → ℝ) (lam : ℝ), Chenciner.IsCCC z m lam → Chenciner.IsRegularEqual z m

def Chenciner.IsCCC : {n : ℕ} → (Fin n → ℂ) → (Fin n → ℝ) → ℝ → Prop :=
fun {n} z m lam =>
  (∀ (i : Fin n), ‖z i‖ = 1) ∧
    Function.Injective z ∧
      (∀ (i : Fin n), 0 < m i) ∧
        ∀ (i : Fin n), ∑ j ∈ Finset.univ.erase i, ↑(m j / ‖z j - z i‖ ^ 3) * (z j - z i) = -↑lam * z i

def Chenciner.IsRegularEqual : {n : ℕ} → (Fin n → ℂ) → (Fin n → ℝ) → Prop :=
fun {n} z m =>
  (∀ (i j : Fin n), m i = m j) ∧ ∃ w σ, ‖w‖ = 1 ∧ ∀ (i : Fin n), z (σ i) = w * cexp (2 * ↑Real.pi * I * ↑↑i / ↑n)
```

(`↑` are the casts `ℝ → ℂ`, `Fin n → ℕ → ℂ`, `ℕ → ℂ`; `σ : Equiv.Perm (Fin n)`.) The statement with
both definitions substituted is `Chenciner.Audit.mainTheorem_unfolded`, whose proof term is
`mainTheorem` itself, so the unfolding is checked by the kernel.

### What is proved, in plain mathematics

Let `n ≥ 0` be an integer, `z_0, …, z_{n-1}` complex numbers, `m_0, …, m_{n-1}` real numbers and
`λ` a real number such that

1. `|z_i| = 1` for all `i` (the bodies lie on the unit circle centred at the origin),
2. the `z_i` are pairwise distinct,
3. `m_i > 0` for all `i`,
4. for every `i`: `∑_{j ≠ i} m_j (z_j − z_i) / |z_j − z_i|³ = −λ z_i`
   (Newtonian central-configuration equations, `G = 1`, with centre the centre of the circle).

Then all the masses are equal, and there are a unit complex number `w` and a permutation `σ` of
the indices with `z_{σ(i)} = w · e^{2π i·i/n}` for all `i`: the bodies are the vertices of a regular
`n`-gon inscribed in the circle (a rotation of the `n`-th roots of unity, up to relabelling).

* **Range of `n`.** Every natural number. `n = 0`: no bodies, hypothesis and conclusion both hold
  trivially. `n = 1`: the hypothesis forces `λ = 0` (empty sum, `z_0 ≠ 0`); the conclusion holds
  with `w = z_0`. `n = 2`: the equations force `z_1 = −z_0` and `m_0 = m_1 = 4λ`; the conclusion
  is that statement (`Geom.main_small`). `n ≥ 3`: the theorem of the preprint.
* **Centre of mass.** No centre-of-mass hypothesis is assumed. What is assumed is that the
  central-configuration equation holds *with respect to the centre of the circle*. For `n ≥ 2`
  this implies `λ > 0` and `∑ m_i z_i = 0` (`Chenciner.lam_pos`, `Chenciner.centred`, restated as
  `Audit.lam_pos_and_centred`). Conversely, Chenciner's setting (a central configuration whose
  centre of mass is the centre of the circle) gives hypothesis 4, since a central configuration
  satisfies the equation with respect to its centre of mass. `PaperTheorem` (also proved,
  `Chenciner.paperTheorem`) is the dimensional form: centre `O`, radius `R > 0`, constant `G > 0`,
  `n ≥ 3`, with the centring hypothesis `∑ m_i (r_i − O) = 0` *also* assumed, as in the preprint.
* **Role of `lam`.** Universally quantified with no sign condition, i.e. the hypothesis is "there
  exists a real `λ`". This is the weakest form; the sign `λ > 0` is a consequence.
* **Masses.** Real and strictly positive (hypothesis 3). The theorem says nothing about zero or
  negative masses.
* **Conclusion.** Both parts: equal masses AND regular polygon up to rotation (`w`) and
  relabelling (`σ`). Reflections need no separate mention (a reflected regular polygon is a
  rotated relabelled one). The radius is normalised to 1 in `MainTheorem`; `PaperTheorem` covers
  radius `R`.

### Attempts to find a defect

* **Inconsistent hypotheses?** No: `Audit.exists_isCCC : ∀ n, ∃ z m lam, IsCCC z m lam` (regular
  `n`-gon with unit masses, through `converse_holds`), and `Audit.exists_isCCC_three` for `n = 3`.
  More strongly, `Converse` is proved for **every** `n` (including 0, 1, 2), giving
  `Audit.isCCC_iff`: for positive masses, `(∃ λ, IsCCC z m λ) ↔ IsRegularEqual z m`.
* **Trivial conclusion?** No: `Audit.not_isRegularEqual_example` (two bodies with masses 1, 2 are
  rejected for any positions) and `Audit.not_isRegularEqual_example'` (the points `1, i, −1` with
  equal masses are rejected; the proof goes through `converse_holds` and `centred`).
  For `n ≥ 1` the division by `(n : ℂ)` in the conclusion is a division by a non-zero number; for
  `n = 0` there is no index `i`.
* **Division by zero (`x / 0 = 0` in Lean).** The only division in the hypothesis is
  `m j / ‖z j − z i‖ ^ 3` with `j ≠ i` (the sum is over `univ.erase i`), and `z` is injective, so
  the denominator is non-zero: `Audit.denominators_ne_zero`. If injectivity were dropped, colliding
  bodies would silently exert zero force; with it the junk value is unreachable. The cast
  `↑(m j / ‖…‖^3)` is the real quotient embedded in `ℂ`, as intended.
* **Exponent and sign.** Force on `i` from `j` is `m_j (z_j − z_i)/|z_j − z_i|³` (attractive,
  inverse-square): the Newtonian law. Right-hand side `−λ z_i` with `λ > 0` forced: the usual
  convention `∑_j m_j (r_j − r_i)/r_ij³ = −λ (r_i − c)`.
* **Intermediate structure `NormCfg`.** The proof passes through a structure of "normalised lifted
  configurations". If that structure were uninhabited or mis-stated, lemmas about it could be
  vacuous, but this cannot affect the meaning of `MainTheorem`, which mentions only `IsCCC` and
  `IsRegularEqual`: `Geom.exists_normCfg` must actually construct a `NormCfg` from any `IsCCC`
  with `n ≥ 3`, and the kernel checks that.
* **Weaker than Chenciner's question?** Residual differences, all conventions: planar bodies as
  complex numbers; circle normalised to the unit circle at the origin and `G = 1` in
  `MainTheorem` (general `O, R, G` in `PaperTheorem`); bodies are distinct points (collisions
  excluded, as in the definition of a central configuration). The question concerns the Newtonian
  potential only, and so does this statement (exponent 3 fixed). I found no way in which the
  statement is vacuous or weaker than the question.

## e. Size

Lines of Lean in the import closure of the root (45 files):

| Directory | Lines | Content |
|-----------|-------|---------|
| `Chenciner.lean` + `Chenciner/*.lean` | 756 | root, `Statement`, `Reduction`, `Scalar`, `Defs`, `Lift`, `Main`, `Audit` |
| `Chenciner/Quadrature/` | 591 | Lemma 1 (weighted quadrature) |
| `Chenciner/Kernels/` | 1487 | Laplace kernels (Part C) |
| `Chenciner/Period/` | 750 | periodisation, cosecant integral (D1–D5) |
| `Chenciner/Balance/` | 652 | balance identities (D6–D10) |
| `Chenciner/Mixed/` | 253 | E1, F1', F4–F6 |
| `Chenciner/Geometry/` | 728 | Part A: small `n`, normalisation, converse |
| `Chenciner/Equality/` | 664 | Part G: equality case |
| `Chenciner/Final/` | 135 | derived items E2, E3, F1–F3, F7, G6 |
| **Total** | **6016** | |

Of these, 503 lines are the `Check.lean`/`Statements.lean` certificate files that restate
skeleton statements and close them by `exact`. Not counted: the skeleton (610 lines, not part of
the proof).

## Independent re-check by the orchestrating session (2026-12-01)

- Deleted the project's build products and rebuilt the root target from clean:
  `Build completed successfully (2991 jobs)`; `#print axioms Chenciner.mainTheorem` gives
  `[propext, Classical.choice, Quot.sound]`.
- Replayed all 44 project modules outside `Blueprint/` through `leanchecker` (the toolchain's
  independent re-checker of compiled declarations): `lake env leanchecker <modules>` exited with
  status 0 and no diagnostics. No negative control was run for the checker itself.
- Not done: a replay in a third-party kernel (e.g. nanoda); review by a human expert.
