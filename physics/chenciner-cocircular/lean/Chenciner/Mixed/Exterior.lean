/-
Blueprint §E, item E1 (`𝓡_A ≥ c(b) 𝓡_B`, `0 ≤ 𝓛_A ≤ 𝓛_B`) and §F, item F1' (linearity of the
exterior sums for `f_L = A - B/4`, `g_L = B - A/4`).
-/
import Chenciner.Balance.Sums
import Chenciner.Kernels.OneSign

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner.Mix

open Chenciner.Bal

variable {n : ℕ} (c : NormCfg n)

/-- **E1.** `𝓡_A ≥ c(b) 𝓡_B` (paper, before (23)). -/
theorem Rsum_AK_ge : cfun c.b * c.Rsum (BK c.L) ≤ c.Rsum (AK c.L) := by
  unfold NormCfg.Rsum
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun p => ?_)
    ((summable_R c (dec_BK c.b_pos c.L_pos)).mul_left _) (summable_R c (dec_AK c.b_pos c.L_pos))
  have h := Kernels.cfun_mul_BK_le_AK c.L_pos c.b_pos (b_le_rightT c p)
  have hq : 0 < c.srcQ p := c.q_pos p.1
  calc cfun c.b * (c.srcQ p * BK c.L (c.rightT p))
      = c.srcQ p * (cfun c.b * BK c.L (c.rightT p)) := by ring
    _ ≤ c.srcQ p * AK c.L (c.rightT p) := mul_le_mul_of_nonneg_left h hq.le

/-- **E1.** `𝓛_A ≤ 𝓛_B`. -/
theorem Lsum_AK_le : c.Lsum (AK c.L) ≤ c.Lsum (BK c.L) := by
  unfold NormCfg.Lsum
  refine Summable.tsum_le_tsum (fun p => ?_)
    (summable_L c (dec_AK c.b_pos c.L_pos)) (summable_L c (dec_BK c.b_pos c.L_pos))
  have hq : 0 < c.srcQ p := c.q_pos p.1
  exact mul_le_mul_of_nonneg_left (Kernels.AK_le_BK c.L_pos (leftT_pos c p)) hq.le

/-- **E1.** `0 ≤ 𝓛_A`. -/
theorem Lsum_AK_nonneg : 0 ≤ c.Lsum (AK c.L) := by
  unfold NormCfg.Lsum
  refine tsum_nonneg fun p => ?_
  have hq : 0 < c.srcQ p := c.q_pos p.1
  exact mul_nonneg hq.le ((Kernels.AK_shape c.L_pos).2.2 _ (leftT_pos c p))

/-- **F1'.** Linearity of the left exterior sum for `f_L`. -/
theorem Lsum_fK : c.Lsum (fK c.L) = c.Lsum (AK c.L) - c.Lsum (BK c.L) / 4 := by
  have h : c.Lsum (fK c.L) = c.Lsum (fun t => AK c.L t - BK c.L t / 4) := rfl
  rw [h, Lsum_sub c (dec_AK c.b_pos c.L_pos) ((dec_BK c.b_pos c.L_pos).div_const 4),
    Lsum_div_const]

/-- **F1'.** Linearity of the right exterior sum for `g_L`. -/
theorem Rsum_gK : c.Rsum (gK c.L) = c.Rsum (BK c.L) - c.Rsum (AK c.L) / 4 := by
  have h : c.Rsum (gK c.L) = c.Rsum (fun t => BK c.L t - AK c.L t / 4) := rfl
  rw [h, Rsum_sub c (dec_BK c.b_pos c.L_pos) ((dec_AK c.b_pos c.L_pos).div_const 4),
    Rsum_div_const]

end Chenciner.Mix
