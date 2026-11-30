import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1
-- Credit: @cole-dexter
--
-- Kummer: the p-adic valuation of choose (2n) n is the number of j in [1, log_p (2n)] with
-- p^j <= n % p^j + n % p^j.  The given j is such a position, so the valuation is positive.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro p n hp hj
  obtain ⟨j, hj1, hj2, hj3⟩ := hj
  have hfact : Fact p.Prime := ⟨hp⟩
  have hval := padicValNat_choose (p := p) (n := 2 * n) (k := n) (b := Nat.log p (2 * n) + 1)
    (by omega) (Nat.lt_succ_self _)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hval
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hj1, by omega⟩, by omega⟩
  have hpos : 0 < padicValNat p ((2 * n).choose n) := by
    rw [hval]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  have hdvd : p ∣ (2 * n).choose n := dvd_of_one_le_padicValNat hpos
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact hdvd
