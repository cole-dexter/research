import Mathlib

/-! # Defect spaces of dimension less than three

The conclusions concern actual linear maps. The shared line below is
the image of a nonzero incoming map killed by both outgoing maps.
-/

namespace WernerDefectSpace

open Module LinearMap

variable {𝕂 E V U W : Type*} [Field 𝕂]
  [AddCommGroup E] [Module 𝕂 E]
  [AddCommGroup V] [Module 𝕂 V]
  [AddCommGroup U] [Module 𝕂 U]
  [AddCommGroup W] [Module 𝕂 W]

/-- A scalar endomorphism factoring through a smaller space vanishes. -/
theorem scalar_factor_zero [FiniteDimensional 𝕂 E] [FiniteDimensional 𝕂 V]
    (a : V →ₗ[𝕂] E) (b : E →ₗ[𝕂] V) (c : 𝕂)
    (small : finrank 𝕂 E < finrank 𝕂 V)
    (factor : b.comp a = c • LinearMap.id) : c = 0 ∧ b.comp a = 0 := by
  have hc : c = 0 := by
    by_contra nz
    have eval (x : V) : b (a x) = c • x := LinearMap.congr_fun factor x
    have inj : Function.Injective a := by
      intro x y hxy
      have h : c • x = c • y := (eval x).symm.trans ((congrArg b hxy).trans (eval y))
      simpa [smul_smul, nz] using congrArg (fun v : V => c⁻¹ • v) h
    exact (not_le_of_gt small) (LinearMap.finrank_le_finrank_of_injective inj)
  exact ⟨hc, by simp [factor, hc]⟩

/-- With defect dimension at most two, any nonzero incoming map killed
by a nonzero outgoing map has image exactly the outgoing kernel. -/
theorem range_eq_kernel_line [FiniteDimensional 𝕂 E]
    (a : U →ₗ[𝕂] E) (b : E →ₗ[𝕂] V) (ha : a ≠ 0) (hb : b ≠ 0)
    (small : finrank 𝕂 E ≤ 2) (zero : b.comp a = 0) :
    LinearMap.range a = LinearMap.ker b ∧ finrank 𝕂 (LinearMap.range a) = 1 := by
  have inc : LinearMap.range a ≤ LinearMap.ker b := LinearMap.range_le_ker_iff.mpr zero
  have pos : 0 < finrank 𝕂 (LinearMap.range a) := by
    apply Nat.pos_of_ne_zero
    exact fun h => ha (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  have bpos : 0 < finrank 𝕂 (LinearMap.range b) := by
    apply Nat.pos_of_ne_zero
    exact fun h => hb (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  have dims := b.finrank_range_add_finrank_ker
  have le := Submodule.finrank_mono inc
  exact ⟨Submodule.eq_of_le_of_finrank_eq inc (by omega), by omega⟩

/-- Two nonzero outgoing maps killing the same nonzero incoming map have
the same one-dimensional kernel. Their targets can be different. -/
theorem common_blocker_line [FiniteDimensional 𝕂 E]
    (a : U →ₗ[𝕂] E) (b : E →ₗ[𝕂] V) (c : E →ₗ[𝕂] W)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (small : finrank 𝕂 E ≤ 2)
    (ba : b.comp a = 0) (ca : c.comp a = 0) :
    LinearMap.ker b = LinearMap.ker c ∧
    LinearMap.range a = LinearMap.ker b ∧ finrank 𝕂 (LinearMap.ker b) = 1 := by
  obtain ⟨h₁, line⟩ := range_eq_kernel_line a b ha hb small ba
  obtain ⟨h₂, _⟩ := range_eq_kernel_line a c ha hc small ca
  exact ⟨h₁.symm.trans h₂, h₁, h₁ ▸ line⟩

/-- In a two-dimensional defect, a rectangle of compositions with three
zero corners has a fourth zero corner. Nonvanishing is needed only for the
shared incoming and outgoing maps at the opposite corner. -/
theorem zero_rectangle {U' : Type*} [AddCommGroup U'] [Module 𝕂 U']
    [FiniteDimensional 𝕂 E] (small : finrank 𝕂 E ≤ 2)
    (a : U →ₗ[𝕂] E) (a' : U' →ₗ[𝕂] E) (b : E →ₗ[𝕂] V) (c : E →ₗ[𝕂] W)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ba : b.comp a = 0) (ba' : b.comp a' = 0) (ca : c.comp a = 0) :
    c.comp a' = 0 := by
  have line := (range_eq_kernel_line a b ha hb small ba).1
  apply LinearMap.range_le_ker_iff.mp
  calc
    LinearMap.range a' ≤ LinearMap.ker b := LinearMap.range_le_ker_iff.mpr ba'
    _ = LinearMap.range a := line.symm
    _ ≤ LinearMap.ker c := LinearMap.range_le_ker_iff.mpr ca

/-- With three distinct nonzero pairs, vanishing of every off-diagonal
composition forces vanishing of the diagonal compositions as well. -/
theorem three_pair_vanishing [FiniteDimensional 𝕂 E] (small : finrank 𝕂 E ≤ 2)
    (a : Fin 3 → U →ₗ[𝕂] E) (b : Fin 3 → E →ₗ[𝕂] V)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (off : ∀ i j, i ≠ j → (b j).comp (a i) = 0) :
    ∀ i j, (b j).comp (a i) = 0 := by
  intro i j
  by_cases eqn : i = j
  · subst j
    obtain ⟨k,l,hk,hl,hkl⟩ : ∃ k l : Fin 3, k ≠ i ∧ l ≠ i ∧ k ≠ l := by
      fin_cases i <;> decide
    exact zero_rectangle small (a k) (a i) (b l) (b i) (ha k) (hb l)
      (off k l hkl) (off i l hl.symm) (off k i hk)
  · exact off i j eqn

end WernerDefectSpace
