import OMAStatements.S_oeis_a054391

open PowerSeries

open OMA.S_oeis_a054391 in
theorem OMA.solution : type_of% @OMA.S_oeis_a054391.main := by
  intro Sq A M B hc hSq hA hM hB
  have hX : (X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_ne_zero
  have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [map_ofNat, map_zero] at this
    norm_num at this
  -- Sq = 1 - X - 2 X^2 M
  have hT : Sq = 1 - X - 2 * X ^ 2 * M := by
    have h1 : (Sq - (1 - X - 2 * X ^ 2 * M)) * (Sq + (1 - X - 2 * X ^ 2 * M)) = 0 := by
      linear_combination hSq + (4 * X ^ 2) * hM
    have h3 : Sq + (1 - X - 2 * X ^ 2 * M) ≠ 0 := by
      intro h
      have := congrArg constantCoeff h
      simp [hc] at this
      try norm_num at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h3)
  have hEne : (X - 1 + X * M : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have hAE : A * (X - 1 + X * M) = (X - 1 + X * M) - X := by
    have h : (2 * X) * (A * (X - 1 + X * M)) = (2 * X) * ((X - 1 + X * M) - X) := by
      have hD : D Sq = 2 * X * (X - 1 + X * M) := by rw [D, hT]; ring
      rw [hD] at hA
      linear_combination hA
    exact mul_left_cancel₀ (mul_ne_zero h2 hX) h
  have hCne : (1 - 2 * X - X ^ 2 * M : PowerSeries ℚ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hB
    exact zero_ne_one hB
  constructor
  · have h : ((X - 1 + X * M) * (1 - 2 * X - X ^ 2 * M)) * (A * (1 - X - X ^ 2 * B)) =
        ((X - 1 + X * M) * (1 - 2 * X - X ^ 2 * M)) * 1 := by
      linear_combination ((1 - 2 * X - X ^ 2 * M) * (1 - X) - X ^ 2) * hAE
        - X ^ 2 * A * (X - 1 + X * M) * hB - X ^ 2 * hM
    exact mul_left_cancel₀ (mul_ne_zero hEne hCne) h
  · have h : (X - 1 + X * M) * (A * (1 - X * M - (X * M) ^ 3)) =
        (X - 1 + X * M) * (1 - X * M - (X * M) ^ 3 + X * M) := by
      linear_combination (1 - X * M - (X * M) ^ 3) * hAE + (X - X ^ 2 * M) * hM
    exact mul_left_cancel₀ hEne h

-- The statement statements/oeis-a054391.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
