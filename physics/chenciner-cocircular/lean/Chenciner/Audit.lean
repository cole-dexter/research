/-
Audit file: axiom check of the final theorems, the main statement with its definitions unfolded,
and sanity lemmas showing that the hypotheses of `MainTheorem` are satisfiable and its conclusion
is not trivial.  See `AUDIT.md`.
-/
import Chenciner.Main
import Chenciner.Reduction

open scoped BigOperators
open Complex

namespace Chenciner

namespace Audit

/-- `MainTheorem` with `IsCCC` and `IsRegularEqual` unfolded (checked by definitional
unfolding: the proof term is `mainTheorem` itself). -/
theorem mainTheorem_unfolded :
    ∀ (n : ℕ) (z : Fin n → ℂ) (m : Fin n → ℝ) (lam : ℝ),
      ((∀ i, ‖z i‖ = 1) ∧ Function.Injective z ∧ (∀ i, 0 < m i) ∧
        ∀ i, ∑ j ∈ Finset.univ.erase i, ((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i)
          = -(lam : ℂ) * z i) →
      ((∀ i j, m i = m j) ∧
        ∃ (w : ℂ) (σ : Equiv.Perm (Fin n)), ‖w‖ = 1 ∧
          ∀ i : Fin n, z (σ i) = w * exp (2 * Real.pi * I * (i : ℂ) / (n : ℂ))) :=
  mainTheorem

/-- The denominators in the force law never vanish under the hypotheses: no use is made of the
convention `x / 0 = 0`. -/
theorem denominators_ne_zero {n : ℕ} {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ}
    (h : IsCCC z m lam) (i j : Fin n) (hij : j ∈ Finset.univ.erase i) :
    ‖z j - z i‖ ^ 3 ≠ 0 := by
  have hne : j ≠ i := (Finset.mem_erase.mp hij).1
  have : z j - z i ≠ 0 := sub_ne_zero.mpr fun e => hne (h.2.1 e)
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr this)

/-- The standard regular `n`-gon with unit masses satisfies `IsRegularEqual`. -/
theorem isRegularEqual_std (n : ℕ) :
    IsRegularEqual (fun i : Fin n => exp (2 * Real.pi * I * (i : ℂ) / (n : ℂ))) (fun _ => 1) :=
  ⟨fun _ _ => rfl, 1, Equiv.refl _, by simp, fun i => by simp⟩

/-- **The hypotheses of `MainTheorem` are satisfiable for every `n`** (by the regular `n`-gon with
unit masses), so the theorem is not vacuous. -/
theorem exists_isCCC (n : ℕ) :
    ∃ (z : Fin n → ℂ) (m : Fin n → ℝ) (lam : ℝ), IsCCC z m lam :=
  ⟨_, _, converse_holds n _ (fun _ => 1) (fun _ => one_pos) (isRegularEqual_std n)⟩

/-- In particular for `n = 3`. -/
theorem exists_isCCC_three :
    ∃ (z : Fin 3 → ℂ) (m : Fin 3 → ℝ) (lam : ℝ), IsCCC z m lam :=
  exists_isCCC 3

/-- For `n ≥ 2` the multiplier is positive and the centre of the circle is the centre of mass:
the hypothesis "centred" of the preprint is a consequence of `IsCCC`. -/
theorem lam_pos_and_centred {n : ℕ} (hn : 2 ≤ n) {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ}
    (h : IsCCC z m lam) : 0 < lam ∧ ∑ i, (m i : ℂ) * z i = 0 :=
  ⟨lam_pos h hn, centred h hn⟩

/-- Characterisation: for positive masses on distinct points, being a centred co-circular central
configuration (for some multiplier) is equivalent to being the equal-mass regular polygon. -/
theorem isCCC_iff {n : ℕ} (z : Fin n → ℂ) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    (∃ lam : ℝ, IsCCC z m lam) ↔ IsRegularEqual z m :=
  ⟨fun ⟨_, h⟩ => mainTheorem n z m _ h, fun h => converse_holds n z m hm h⟩

/-- The conclusion is not trivially true: it fails for unequal masses. -/
theorem not_isRegularEqual_example (z : Fin 2 → ℂ) : ¬ IsRegularEqual z ![1, 2] := by
  intro h
  have := h.1 0 1
  norm_num at this

/-- The conclusion is not trivially true in the positions either: three points that are not an
equilateral triangle (`1, i, -1`) with equal masses are rejected. -/
theorem not_isRegularEqual_example' : ¬ IsRegularEqual ![1, I, -1] (fun _ : Fin 3 => (1 : ℝ)) := by
  intro h
  have hccc := converse_holds 3 _ _ (fun _ => one_pos) h
  obtain ⟨lam, h⟩ := hccc
  have hc := centred h (by norm_num)
  simp [Fin.sum_univ_three] at hc

end Audit

end Chenciner

#print Chenciner.MainTheorem
#print Chenciner.IsCCC
#print Chenciner.IsRegularEqual
#print Chenciner.Converse
#print Chenciner.PaperTheorem
#check (Chenciner.mainTheorem : Chenciner.MainTheorem)
#check (Chenciner.converse_holds : Chenciner.Converse)
#check (Chenciner.paperTheorem : Chenciner.PaperTheorem)
#print axioms Chenciner.mainTheorem
#print axioms Chenciner.converse_holds
#print axioms Chenciner.paperTheorem
#print axioms Chenciner.Audit.mainTheorem_unfolded
#print axioms Chenciner.Audit.exists_isCCC
#print axioms Chenciner.Audit.isCCC_iff
#print axioms Chenciner.Audit.not_isRegularEqual_example'
