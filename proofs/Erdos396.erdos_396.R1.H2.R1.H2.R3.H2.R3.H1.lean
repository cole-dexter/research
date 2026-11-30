import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3
-- Credit: @cole-dexter
--
-- Since p > k + 1, at most one of n, n - 1, ..., n - k is divisible by p (two of them would give
-- p | j - i with 0 < j - i <= k < p).  So the sum of the valuations has at most one nonzero term.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro k n p m hp hkn hkp hm
  have key : ∀ i j : ℕ, i < j → j ≤ k → p ∣ n - i → p ∣ n - j → False := by
    intro i j hij hjk hdi hdj
    obtain ⟨x, hx⟩ := hdi
    obtain ⟨y, hy⟩ := hdj
    have he : j - i = p * (x - y) := by
      rw [Nat.mul_sub, ← hx, ← hy]
      omega
    have hd : p ∣ j - i := ⟨x - y, he⟩
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  by_cases h : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i0, hi0, hd0⟩ := h
    rw [Finset.sum_eq_single_of_mem i0 hi0]
    · exact hm i0 (by rw [Finset.mem_range] at hi0; omega)
    · intro j hj hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hdj
      rw [Finset.mem_range] at hi0 hj
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact key j i0 hlt (by omega) hdj hd0
      · exact key i0 j hgt (by omega) hd0 hdj
  · push_neg at h
    have hz : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
      Finset.sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd (h i hi))
    rw [hz]
    exact Nat.zero_le m
