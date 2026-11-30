import OMAStatements.S_oeis_a054391

namespace OMA.Aux_oeis_a054391

open PowerSeries OMA.S_oeis_a054391

theorem ne_zero_of_cc {f : PowerSeries ℚ} {c : ℚ} (h : constantCoeff f = c) (hc : c ≠ 0) :
    f ≠ 0 := by
  rintro rfl
  simp at h
  exact hc h.symm

theorem key : ∀ Sq A M B : PowerSeries ℚ,
    constantCoeff Sq = 1 → Sq ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
    A * D Sq = D Sq - 2 * X ^ 2 →
    M * (1 - X - X ^ 2 * M) = 1 →
    B * (1 - 2 * X - X ^ 2 * M) = 1 →
    A * (1 - X - X ^ 2 * B) = 1 ∧
    A * (1 - X * M - (X * M) ^ 3) = 1 - X * M - (X * M) ^ 3 + X * M := by
  intro Sq A M B hc hsq hA hM hB
  have hS : Sq = 1 - X - 2 * X ^ 2 * M := by
    have h0 : (Sq - (1 - X - 2 * X ^ 2 * M)) * (Sq + (1 - X - 2 * X ^ 2 * M)) = 0 := by
      linear_combination hsq + 4 * X ^ 2 * hM
    have hne : Sq + (1 - X - 2 * X ^ 2 * M) ≠ 0 := by
      apply ne_zero_of_cc (c := 2) _ (by norm_num)
      simp [hc]
      norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hne)
  have hX : (2 * X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h1 := congrArg (coeff 1) h
    simp at h1
    rw [map_ofNat] at h1
    norm_num at h1
  have hAE : A * (X - 1 + X * M) = (X - 1 + X * M) - X := by
    apply mul_left_cancel₀ hX
    have : D Sq = 2 * X * (X - 1 + X * M) := by
      rw [D, hS]; ring
    rw [this] at hA
    linear_combination hA
  have hE : (X - 1 + X * M : PowerSeries ℚ) ≠ 0 := by
    apply ne_zero_of_cc (c := -1) _ (by norm_num)
    simp
  have hP : (1 - 2 * X - X ^ 2 * M : PowerSeries ℚ) ≠ 0 := by
    apply ne_zero_of_cc (c := 1) _ (by norm_num)
    simp
  constructor
  · apply mul_right_cancel₀ (mul_ne_zero hP hE)
    linear_combination ((1 - X) * (1 - 2 * X - X ^ 2 * M) - X ^ 2) * hAE
      - X ^ 2 * (X - 1 + X * M) * A * hB - X ^ 2 * hM
  · apply mul_right_cancel₀ hE
    linear_combination (1 - X * M - (X * M) ^ 3) * hAE + (X - X ^ 2 * M) * hM

end OMA.Aux_oeis_a054391

open OMA.S_oeis_a054391 in
theorem OMA.solution : type_of% @OMA.S_oeis_a054391.main := OMA.Aux_oeis_a054391.key
