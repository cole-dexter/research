import OMAStatements.S_mo_240253

namespace OMA.P_mo_240253

open PowerSeries

lemma ind_inv (k : ℕ) (hk : 0 < k) :
    (1 - X ^ k : PowerSeries ℚ)⁻¹ = PowerSeries.mk fun t : ℕ => if k ∣ t then (1 : ℚ) else 0 := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [hk.ne'])]
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.not_le.2 hk]
  · rw [coeff_one, if_neg hn.ne']
    by_cases hkn : k ≤ n
    · rw [if_pos hkn, PowerSeries.coeff_mk]
      have : k ∣ n ↔ k ∣ n - k := by
        rw [show n = n - k + k by omega]
        simp
      by_cases h : k ∣ n
      · rw [if_pos h, if_pos (this.1 h)]; ring
      · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]; ring
    · rw [if_neg hkn, if_neg (fun h => hkn (Nat.le_of_dvd hn h))]; ring

end OMA.P_mo_240253

open OMA.P_mo_240253 in
theorem OMA.solution : type_of% @OMA.S_mo_240253.main := by
  rw [ind_inv 2 (by norm_num), ind_inv 3 (by norm_num), ind_inv 6 (by norm_num)]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_mk]
  have h6 : 6 ∣ n ↔ 2 ∣ n ∧ 3 ∣ n := by
    constructor
    · intro h; exact ⟨dvd_trans (by norm_num) h, dvd_trans (by norm_num) h⟩
    · rintro ⟨h2, h3⟩; exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3
  by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n <;> simp [h2, h3, h6]
