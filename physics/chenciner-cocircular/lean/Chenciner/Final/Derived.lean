/-
Final assembly, part 1: the *derived* items of the blueprint (E2, E3, F1, F2, F3, F7, G6),
re-derived from the proved lemmas of `Chenciner/Kernels`, `Chenciner/Balance`, `Chenciner/Mixed`,
`Chenciner/Equality` (never from the skeleton).  Namespace `Chenciner.Final`.

Paper: hexagon:2610.00526, Sections 5–9.
-/
import Chenciner.Kernels.Bounds
import Chenciner.Kernels.OneSign
import Chenciner.Balance.Rows
import Chenciner.Mixed.Exterior
import Chenciner.Mixed.Gamma
import Chenciner.Equality.ExpSum
import Chenciner.Equality.ExpSumEq
import Chenciner.Quadrature.Corollaries
import Chenciner.Scalar

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner

namespace Final

variable {n : ℕ} (c : NormCfg n)

/-- **E2.** Eq. (23), non-strict. -/
theorem balance_ineq :
    cfun c.b * (UK c.L 1 + (1 - c.b) * DK c.L) ≤ c.b * UK c.L 1 - (1 - c.b) * DK c.L := by
  have h1 := Bal.balance_AB c
  have h2 := Bal.balance_BA c
  have h3 := Mix.Rsum_AK_ge c
  have h4 := Mix.Lsum_AK_le c
  have h5 := Mix.Lsum_AK_nonneg c
  have h6 := (cfun_lt_one c.b_pos).le
  have h7 : cfun c.b * c.Lsum (AK c.L) ≤ c.Lsum (AK c.L) := mul_le_of_le_one_left h5 h6
  rw [← h1, ← h2, mul_add]
  linarith

/-- **E3.** Eq. (26): `b > 7/10`. -/
theorem seven_tenths_lt_b : 7 / 10 < c.b := by
  refine seven_tenths_lt c.b_pos ?_
  have h := balance_ineq c
  obtain ⟨hU1, hU2⟩ := Kernels.UK_one_bounds c.two_lt_L.le
  have hD := Kernels.one_le_DK (L := c.L) (by linarith [c.two_lt_L])
  have hb := c.b_le_one
  have hc := cfun_pos c.b_pos
  have h1 : 0 ≤ (1 - c.b) * (1 + cfun c.b) * (DK c.L - UK c.L 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 : 0 ≤ (2 * c.b - 1 - cfun c.b * (2 - c.b)) * UK c.L 1 := by nlinarith
  have h3 := nonneg_of_mul_nonneg_left h2 (by linarith : 0 < UK c.L 1)
  linarith

/-- **F1.** Eq. (30): Lemma 1 applied to `f_L` on the left (`d = 1`) and `g_L` on the right
(`d = b`). -/
theorem Lsum_fK_le : c.Lsum (fK c.L) ≤ ∑' j : ℕ, fK c.L ((j : ℝ) + 1) := by
  obtain ⟨hconv, hanti, hnn⟩ := Kernels.fK_shape c.L_pos
  have hsum := Kernels.summable_fK c.L_pos
  have h := (quadrature_tsum one_pos c.sepSource_left hconv hanti hnn
    (by simpa using hsum)).2
  simpa [NormCfg.Lsum] using h

theorem Rsum_gK_le :
    c.Rsum (gK c.L) ≤ c.b * ∑' j : ℕ, gK c.L (((j : ℝ) + 1) * c.b) := by
  obtain ⟨hconv, hanti, hnn⟩ := Kernels.gK_shape c.L_pos
  have hsub : Ici c.b ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.mpr c.b_pos
  exact (quadrature_tsum c.b_pos c.sepSource_right (hconv.subset hsub (convex_Ici _))
    (hanti.mono hsub) (fun x hx => hnn x (lt_of_lt_of_le c.b_pos hx))
    (Kernels.summable_gK c.L_pos c.b_pos)).2

/-- **F2.** Eq. (31), after eliminating `∑ f_L(j)` with the telescoping identity (32). -/
theorem mixed_ineq :
    (1 - c.b) * (UK c.L 1 + 5 * DK c.L) / 4
      ≤ c.b * ∑' j : ℕ, gK c.L (((j : ℝ) + 1) * c.b) - ∑' j : ℕ, gK c.L ((j : ℝ) + 1) := by
  have h1 := Bal.balance_AB c
  have h2 := Bal.balance_BA c
  have h3 := Lsum_fK_le c
  have h4 := Rsum_gK_le c
  have h5 := Kernels.tsum_fK_add_gK (L := c.L) (by linarith [c.two_lt_L])
  have h6 := Mix.Lsum_fK c
  have h7 := Mix.Rsum_gK c
  linarith

/-- **F3.** Finite-period correction: `Γ_L(b) - Γ_L(1) ≤ Γ_∞(b) - Γ_∞(1)` for `b ≤ 1`. -/
theorem gamma_compare {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (hb1 : b ≤ 1) :
    b * ∑' j : ℕ, gK L (((j : ℝ) + 1) * b) - ∑' j : ℕ, gK L ((j : ℝ) + 1)
      ≤ b * ∑' j : ℕ, gInf (((j : ℝ) + 1) * b) - ∑' j : ℕ, gInf ((j : ℝ) + 1) := by
  obtain ⟨hconv, hanti, hnn⟩ := Kernels.gInf_sub_gK_shape hL
  have hsub : Ici b ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.mpr hb
  have hs1 := Kernels.summable_gInf hb
  have hs2 := Kernels.summable_gK hL hb
  have hs3 := Kernels.summable_gInf one_pos
  have hs4 := Kernels.summable_gK hL one_pos
  have h := (lattice_sum_antitone hb hb1 (hconv.subset hsub (convex_Ici _)) (hanti.mono hsub)
    (fun x hx => hnn x (lt_of_lt_of_le hb hx)) (hs1.sub hs2)).2
  rw [hs1.tsum_sub hs2, hs3.tsum_sub hs4] at h
  simp only [mul_one, one_mul] at h
  linarith

/-- **F7.** Eq. (41): `b = 1`. -/
theorem b_eq_one : c.b = 1 := by
  by_contra hne
  have hb1 : c.b < 1 := lt_of_le_of_ne c.b_le_one hne
  have hb7 := seven_tenths_lt_b c
  have hL : 0 < c.L := by linarith [c.two_lt_L]
  have h1 := mixed_ineq c
  have h2 := gamma_compare hL c.b_pos c.b_le_one
  have h3 := Mix.gamma_chord hb7.le c.b_le_one
  have h4 := Mix.gamma_endpoint
  obtain ⟨hU1, -⟩ := Kernels.UK_one_bounds c.two_lt_L.le
  have hD := Kernels.one_le_DK hL
  have hη : 0 < (1 - c.b) / (3 / 10) := by
    have : 0 < 1 - c.b := by linarith
    positivity
  have h5 := mul_lt_mul_of_pos_left h4 hη
  have h6 : (1 - c.b) / (3 / 10) * (13 / 9 * (3 / 10)) = 13 / 9 * (1 - c.b) := by ring
  have h7 : 13 / 9 * (1 - c.b) ≤ (1 - c.b) * (UK c.L 1 + 5 * DK c.L) / 4 := by
    have : 0 ≤ (1 - c.b) * (UK c.L 1 + 5 * DK c.L - 52 / 9) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

/-- **G3**, unconditional: the exponential sums agree for every `s > 0`. -/
theorem expSum_eq {s : ℝ} (hs : 0 < s) :
    c.expSum s * (Real.exp s - 1) = Real.exp (s * c.L) - 1 :=
  Chenciner.Eq.expSum_eq c (b_eq_one c) hs

/-- **G6. Core theorem**: a normalised configuration is the unit lattice of period `n`. -/
theorem core :
    c.L = n ∧ (∀ i, c.q i = 1) ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i, c.x (σ i) = (i : ℝ) :=
  EqCase.lattice_of_expSum_eq c fun _ hs => expSum_eq c hs

end Final

end Chenciner
