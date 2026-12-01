/- Blueprint §E–F: `b > 7/10` and `b = 1` (paper, Sections 5–7).  Statements only. -/
import Chenciner.Blueprint.Balance
import Chenciner.Quadrature.Corollaries

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner

variable {n : ℕ} (c : NormCfg n)

/-- **E1.** `𝓡_A ≥ c(b) 𝓡_B` and `𝓛_A ≤ 𝓛_B` (paper, before (23)). -/
theorem NormCfg.Rsum_AK_ge : cfun c.b * c.Rsum (BK c.L) ≤ c.Rsum (AK c.L) := by
  sorry

theorem NormCfg.Lsum_AK_le : c.Lsum (AK c.L) ≤ c.Lsum (BK c.L) := by
  sorry

theorem NormCfg.Lsum_AK_nonneg : 0 ≤ c.Lsum (AK c.L) := by
  sorry

/-- **E2.** Eq. (23), non-strict. -/
theorem NormCfg.balance_ineq :
    cfun c.b * (UK c.L 1 + (1 - c.b) * DK c.L) ≤ c.b * UK c.L 1 - (1 - c.b) * DK c.L := by
  have h1 := c.balance_AB
  have h2 := c.balance_BA
  have h3 := c.Rsum_AK_ge
  have h4 := c.Lsum_AK_le
  have h5 := c.Lsum_AK_nonneg
  have h6 := (cfun_lt_one c.b_pos).le
  have h7 : cfun c.b * c.Lsum (AK c.L) ≤ c.Lsum (AK c.L) := mul_le_of_le_one_left h5 h6
  rw [← h1, ← h2, mul_add]
  linarith

/-- **E3.** Eq. (26): `b > 7/10` (uses the proved scalar lemma `seven_tenths_lt`). -/
theorem NormCfg.seven_tenths_lt_b : 7 / 10 < c.b := by
  refine seven_tenths_lt c.b_pos ?_
  have h := c.balance_ineq
  obtain ⟨hU1, hU2⟩ := UK_one_bounds c.two_lt_L.le
  have hD := one_le_DK (L := c.L) (by linarith [c.two_lt_L])
  have hb := c.b_le_one
  have hc := cfun_pos c.b_pos
  have h1 : 0 ≤ (1 - c.b) * (1 + cfun c.b) * (DK c.L - UK c.L 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 : 0 ≤ (2 * c.b - 1 - cfun c.b * (2 - c.b)) * UK c.L 1 := by nlinarith
  have h3 := nonneg_of_mul_nonneg_left h2 (by linarith : 0 < UK c.L 1)
  linarith

/-- **F1.** Eq. (30): Lemma 1 applied to `f_L` on the left (`d = 1`) and `g_L` on the right
(`d = b`). -/
theorem NormCfg.Lsum_fK_le : c.Lsum (fK c.L) ≤ ∑' j : ℕ, fK c.L ((j : ℝ) + 1) := by
  obtain ⟨hconv, hanti, hnn⟩ := fK_shape c.L_pos
  have hsum := summable_fK c.L_pos
  have h := (quadrature_tsum one_pos c.sepSource_left hconv hanti hnn
    (by simpa using hsum)).2
  simpa [NormCfg.Lsum] using h

theorem NormCfg.Rsum_gK_le :
    c.Rsum (gK c.L) ≤ c.b * ∑' j : ℕ, gK c.L (((j : ℝ) + 1) * c.b) := by
  obtain ⟨hconv, hanti, hnn⟩ := gK_shape c.L_pos
  have hsub : Ici c.b ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.mpr c.b_pos
  exact (quadrature_tsum c.b_pos c.sepSource_right (hconv.subset hsub (convex_Ici _))
    (hanti.mono hsub) (fun x hx => hnn x (lt_of_lt_of_le c.b_pos hx))
    (summable_gK c.L_pos c.b_pos)).2

/-- **F1'.** Linearity of the exterior sums (needs the summability D6d). -/
theorem NormCfg.Lsum_fK : c.Lsum (fK c.L) = c.Lsum (AK c.L) - c.Lsum (BK c.L) / 4 := by
  sorry

theorem NormCfg.Rsum_gK : c.Rsum (gK c.L) = c.Rsum (BK c.L) - c.Rsum (AK c.L) / 4 := by
  sorry

/-- **F2.** Eq. (31), after eliminating `∑ f_L(j)` with the telescoping identity (32):
`Γ_L(b) - Γ_L(1) ≥ (1 - b)(U(1) + 5D)/4`, where `Γ_L(b) = b ∑_{j≥1} g_L(jb)`. -/
theorem NormCfg.mixed_ineq :
    (1 - c.b) * (UK c.L 1 + 5 * DK c.L) / 4
      ≤ c.b * ∑' j : ℕ, gK c.L (((j : ℝ) + 1) * c.b) - ∑' j : ℕ, gK c.L ((j : ℝ) + 1) := by
  have h1 := c.balance_AB
  have h2 := c.balance_BA
  have h3 := c.Lsum_fK_le
  have h4 := c.Rsum_gK_le
  have h5 := tsum_fK_add_gK (L := c.L) (by linarith [c.two_lt_L])
  have h6 := c.Lsum_fK
  have h7 := c.Rsum_gK
  linarith

/-- **F3.** Finite-period correction (replaces (35)–(37)): since `g - g_L` is convex, antitone
and nonnegative, `b ↦ b ∑ (g - g_L)(jb)` is nonincreasing (Lemma 1 with a lattice as source), so
`Γ_L(b) - Γ_L(1) ≤ Γ_∞(b) - Γ_∞(1)` for `b ≤ 1`. -/
theorem gamma_compare {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (hb1 : b ≤ 1) :
    b * ∑' j : ℕ, gK L (((j : ℝ) + 1) * b) - ∑' j : ℕ, gK L ((j : ℝ) + 1)
      ≤ b * ∑' j : ℕ, gInf (((j : ℝ) + 1) * b) - ∑' j : ℕ, gInf ((j : ℝ) + 1) := by
  obtain ⟨hconv, hanti, hnn⟩ := gInf_sub_gK_shape hL
  have hsub : Ici b ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.mpr hb
  have hs1 := summable_gInf hb
  have hs2 := summable_gK hL hb
  have hs3 := summable_gInf one_pos
  have hs4 := summable_gK hL one_pos
  have h := (lattice_sum_antitone hb hb1 (hconv.subset hsub (convex_Ici _)) (hanti.mono hsub)
    (fun x hx => hnn x (lt_of_lt_of_le hb hx)) (hs1.sub hs2)).2
  rw [hs1.tsum_sub hs2, hs3.tsum_sub hs4] at h
  simp only [mul_one, one_mul] at h
  linarith

/-- **F4.** `u ↦ u g(u)` is convex on `(0, ∞)` (paper (34)). -/
theorem convexOn_mul_gInf : ConvexOn ℝ (Ioi 0) (fun u => u * gInf u) := by
  sorry

/-- **F5.** Chord inequality on `[7/10, 1]` for `Γ_∞(b) = b ∑ g(jb)` (paper (40)). -/
theorem gamma_chord {b : ℝ} (hb : 7 / 10 ≤ b) (hb1 : b ≤ 1) :
    b * ∑' j : ℕ, gInf (((j : ℝ) + 1) * b) - ∑' j : ℕ, gInf ((j : ℝ) + 1)
      ≤ (1 - b) / (3 / 10) *
        (7 / 10 * ∑' j : ℕ, gInf (((j : ℝ) + 1) * (7 / 10)) - ∑' j : ℕ, gInf ((j : ℝ) + 1)) := by
  sorry

/-- **F6.** The endpoint: `Γ_∞(7/10) - Γ_∞(1) < (13/9)(3/10)` (from the proved
`endpoint_rational`, `tail_cubes'`, `gInf_le_inv_cube`). -/
theorem gamma_endpoint :
    7 / 10 * ∑' j : ℕ, gInf (((j : ℝ) + 1) * (7 / 10)) - ∑' j : ℕ, gInf ((j : ℝ) + 1)
      < 13 / 9 * (3 / 10) := by
  sorry

/-- **F7.** Eq. (41): `b = 1`. -/
theorem NormCfg.b_eq_one : c.b = 1 := by
  by_contra hne
  have hb1 : c.b < 1 := lt_of_le_of_ne c.b_le_one hne
  have hb7 := c.seven_tenths_lt_b
  have hL : 0 < c.L := by linarith [c.two_lt_L]
  have h1 := c.mixed_ineq
  have h2 := gamma_compare hL c.b_pos c.b_le_one
  have h3 := gamma_chord hb7.le c.b_le_one
  have h4 := gamma_endpoint
  obtain ⟨hU1, -⟩ := UK_one_bounds c.two_lt_L.le
  have hD := one_le_DK hL
  have hη : 0 < (1 - c.b) / (3 / 10) := by have : 0 < 1 - c.b := by linarith
                                           positivity
  have h5 := mul_lt_mul_of_pos_left h4 hη
  have h6 : (1 - c.b) / (3 / 10) * (13 / 9 * (3 / 10)) = 13 / 9 * (1 - c.b) := by ring
  have h7 : 13 / 9 * (1 - c.b) ≤ (1 - c.b) * (UK c.L 1 + 5 * DK c.L) / 4 := by
    have : 0 ≤ (1 - c.b) * (UK c.L 1 + 5 * DK c.L - 52 / 9) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

end Chenciner
