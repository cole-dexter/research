/-
Blueprint D1: the Mittag-Leffler expansion of the cosecant, from Mathlib's cotangent series
(`cot_series_rep'`) via `csc y = cot (y/2) - cot y`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

open Complex in
/-- The cotangent series as a `HasSum`. -/
private lemma hasSum_cotTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / (z - ((n : ℂ) + 1)) + 1 / (z + ((n : ℂ) + 1)))
      (Real.pi * Complex.cot (Real.pi * z) - 1 / z) := by
  have h := (summable_cotTerm hz).hasSum
  rw [show (∑' n : ℕ, cotTerm z n) = Real.pi * Complex.cot (Real.pi * z) - 1 / z from
    (cot_series_rep' hz).symm] at h
  exact h

private lemma cot_half_sub_cot {y : ℂ} (hy : Complex.sin y ≠ 0) :
    Complex.cot (y / 2) - Complex.cot y = 1 / Complex.sin y := by
  have h2 : Complex.sin y = 2 * Complex.sin (y / 2) * Complex.cos (y / 2) := by
    rw [← Complex.sin_two_mul]; congr 1; ring
  have h3 : Complex.cos y = 2 * Complex.cos (y / 2) ^ 2 - 1 := by
    rw [← Complex.cos_two_mul]; congr 1; ring
  have hs : Complex.sin (y / 2) ≠ 0 := by
    intro h; apply hy; rw [h2, h]; ring
  have hc : Complex.cos (y / 2) ≠ 0 := by
    intro h; apply hy; rw [h2, h]; ring
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, h2, h3]
  field_simp
  ring

namespace Chenciner.Period

/-- Complex form of the cosecant expansion. -/
theorem hasSum_csc_complex {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * (1 / (z - ((n : ℂ) + 1)) + 1 / (z + ((n : ℂ) + 1))))
      (Real.pi / Complex.sin (Real.pi * z) - 1 / z) := by
  have hz0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hz2 : z / 2 ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff] at hz ⊢
    rintro ⟨n, hn⟩
    exact hz ⟨2 * n, by push_cast; rw [hn]; ring⟩
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := sin_pi_mul_ne_zero hz
  have h1 := hasSum_cotTerm hz
  have h2 := hasSum_cotTerm hz2
  set b : ℕ → ℂ := fun n => 1 / (z - ((n : ℂ) + 1)) + 1 / (z + ((n : ℂ) + 1)) with hb
  set A : ℂ := Real.pi * Complex.cot (Real.pi * (z / 2)) - 1 / (z / 2) with hA
  set B : ℂ := Real.pi * Complex.cot (Real.pi * z) - 1 / z with hB
  -- odd-indexed terms of the series for `z` are half the terms of the series for `z / 2`
  have hodd : HasSum (fun k : ℕ => b (2 * k + 1)) (A / 2) := by
    refine (h2.div_const 2).congr_fun ?_
    intro k
    have ha : z - ((k : ℂ) + 1) * 2 ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz (-(2 * (k : ℤ) + 2))
      intro h; apply this; push_cast at h ⊢; linear_combination h
    have hb' : z + ((k : ℂ) + 1) * 2 ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz (2 * (k : ℤ) + 2)
      intro h; apply this; push_cast at h ⊢; linear_combination h
    have e1 : z / 2 - ((k : ℂ) + 1) = (z - ((k : ℂ) + 1) * 2) / 2 := by ring
    have e2 : z / 2 + ((k : ℂ) + 1) = (z + ((k : ℂ) + 1) * 2) / 2 := by ring
    have e3 : z - (((2 * k + 1 : ℕ) : ℂ) + 1) = z - ((k : ℂ) + 1) * 2 := by push_cast; ring
    have e4 : z + (((2 * k + 1 : ℕ) : ℂ) + 1) = z + ((k : ℂ) + 1) * 2 := by push_cast; ring
    simp only [hb, e1, e2, e3, e4]
    field_simp
  have heven : HasSum (fun k : ℕ => b (2 * k)) (B - A / 2) := by
    have hs : Summable (fun k : ℕ => b (2 * k)) :=
      h1.summable.comp_injective (fun a c h => by simpa using h)
    have := (hs.hasSum.even_add_odd hodd).unique h1
    have e : (∑' k : ℕ, b (2 * k)) = B - A / 2 := by rw [← this]; ring
    rw [← e]; exact hs.hasSum
  have key : HasSum (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * b n) (-(B - A / 2) + A / 2) := by
    refine HasSum.even_add_odd (heven.neg.congr_fun ?_) (hodd.congr_fun ?_)
    · intro k; simp [pow_succ]
    · intro k; simp [pow_succ]
  convert key using 1
  have hc := cot_half_sub_cot (y := Real.pi * z) hsin
  have e5 : (Real.pi : ℂ) * (z / 2) = Real.pi * z / 2 := by ring
  simp only [hA, hB, e5]
  have : (Real.pi : ℂ) / Complex.sin (Real.pi * z)
      = Real.pi * (Complex.cot (Real.pi * z / 2) - Complex.cot (Real.pi * z)) := by
    rw [hc]; ring
  rw [this]; field_simp; ring

/-- **D1.** Mittag-Leffler expansion of the cosecant:
`π / sin (π x) = 1/x + ∑_{n ≥ 1} (-1)^n (1/(x - n) + 1/(x + n))`. -/
theorem hasSum_csc {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * (1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1))))
      (Real.pi / Real.sin (Real.pi * x) - 1 / x) := by
  have hz : (x : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    exact hx n (by exact_mod_cast hn.symm)
  have h := hasSum_csc_complex hz
  rw [← Complex.hasSum_ofReal]
  convert h using 1
  · funext n; push_cast; ring
  · push_cast; ring

end Chenciner.Period
