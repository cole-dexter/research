/- Cole Dexter and GPT 6.2 Astra. -/
import RenyiLShape

namespace RankThreeRenyi

/-- The power sum of the marginal on the labels x,y,z of the atoms.
    An unoccupied label contributes zero for positive p. -/
noncomputable def marginalPower {L : Type*} [DecidableEq L]
    (p a b c : ℝ) (x y z : L) : ℝ :=
  ∑ t ∈ ({x,y,z} : Finset L),
    ((if t = x then a else 0) + (if t = y then b else 0) + (if t = z then c else 0)) ^ p

private theorem marginal_cases {L : Type*} [DecidableEq L]
    (p a b c : ℝ) (total : a+b+c=1) (x y z : L) :
    (x=y ∧ y=z ∧ marginalPower p a b c x y z = 1) ∨
    (x=y ∧ marginalPower p a b c x y z = (a+b)^p+c^p) ∨
    (x=z ∧ marginalPower p a b c x y z = (a+c)^p+b^p) ∨
    (y=z ∧ marginalPower p a b c x y z = (b+c)^p+a^p) ∨
    marginalPower p a b c x y z = a^p+b^p+c^p := by
  by_cases xy : x=y
  · subst y
    by_cases xz : x=z
    · subst z
      exact Or.inl ⟨rfl, rfl, by simp [marginalPower, total]⟩
    · exact Or.inr (Or.inl ⟨rfl, by simp [marginalPower, Finset.sum_insert, xz, Ne.symm xz]⟩)
  by_cases xz : x=z
  · subst z
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [marginalPower, Finset.sum_insert, xy, Ne.symm xy, add_comm]⟩))
  by_cases yz : y=z
  · subst z
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [marginalPower, Finset.sum_insert, xy, Ne.symm xy, add_comm]⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (by
    simp [marginalPower, Finset.sum_insert, xy, xz, yz, Ne.symm xy, Ne.symm xz, Ne.symm yz, add_assoc]))))

set_option maxHeartbeats 1500000 in
theorem threeAtomTable {R C : Type*} [DecidableEq R] [DecidableEq C]
    {p a b c : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (total : a+b+c=1)
    (r₁ r₂ r₃ : R) (c₁ c₂ c₃ : C)
    (h₁₂ : r₁ ≠ r₂ ∨ c₁ ≠ c₂) (h₁₃ : r₁ ≠ r₃ ∨ c₁ ≠ c₃)
    (h₂₃ : r₂ ≠ r₃ ∨ c₂ ≠ c₃) :
    a^p + b^p + c^p ≤ marginalPower p a b c r₁ r₂ r₃ *
      marginalPower p a b c c₁ c₂ c₃ := by
  have ab := Real.rpow_add_le_add_rpow ha hb hp.le hp'.le
  have ac := Real.rpow_add_le_add_rpow ha hc hp.le hp'.le
  have bc := Real.rpow_add_le_add_rpow hb hc hp.le hp'.le
  have pr₁ := Real.rpow_add_le_add_rpow (add_nonneg ha hb) hc hp.le hp'.le
  have pr₂ := Real.rpow_add_le_add_rpow (add_nonneg ha hc) hb hp.le hp'.le
  have pr₃ := Real.rpow_add_le_add_rpow (add_nonneg hb hc) ha hp.le hp'.le
  have t₂ : a+c+b=1 := by linarith
  have t₃ : b+c+a=1 := by linarith
  rw [total, Real.one_rpow] at pr₁
  rw [t₂, Real.one_rpow] at pr₂
  rw [t₃, Real.one_rpow] at pr₃
  have jpos : 0 ≤ a^p+b^p+c^p := by positivity
  have jone : 1 ≤ a^p+b^p+c^p := by linarith
  have hA := lShape_le hp hp' ha hb hc total
  have hB := lShape_le hp hp' hb ha hc (show b+a+c=1 by linarith)
  have hC := lShape_le hp hp' hc ha hb (show c+a+b=1 by linarith)
  have full₁ := mul_le_mul_of_nonneg_left pr₁ jpos
  have full₂ := mul_le_mul_of_nonneg_left pr₂ jpos
  have full₃ := mul_le_mul_of_nonneg_left pr₃ jpos
  have full₄ := mul_le_mul_of_nonneg_left jone jpos
  simp only [mul_one] at full₁ full₂ full₃ full₄
  rcases marginal_cases p a b c total r₁ r₂ r₃ with
    ⟨rx, ry, hr⟩ | ⟨rx, hr⟩ | ⟨rx, hr⟩ | ⟨rx, hr⟩ | hr <;>
    rcases marginal_cases p a b c total c₁ c₂ c₃ with
      ⟨cx, cy, hs⟩ | ⟨cx, hs⟩ | ⟨cx, hs⟩ | ⟨cx, hs⟩ | hs <;>
    rw [hr, hs] <;>
    first | solve | simp only [mul_one, add_assoc, add_comm, add_left_comm, mul_comm] at *
                    assumption
                  | grind only

#print axioms threeAtomTable
end RankThreeRenyi
