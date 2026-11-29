import LozengeGeometry

/-! Counts barycentric roots with three specified lower bounds.
Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

namespace Lozenge
open Finset

private theorem inner_threshold (l j k : ℕ) :
    (∑ b ∈ range (l+1), if j≤b ∧ k≤l-b then (1:ℕ) else 0) = l+1-(j+k) := by
  rw [← card_filter]
  have set_eq : (range (l+1)).filter (fun b => j≤b ∧ k≤l-b) = Ico j (l+1-k) := by
    ext b
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [set_eq,Nat.card_Ico]
  omega

private theorem triangular_tail (N i : ℕ) :
    (∑ a ∈ range N, if i≤a then N-a else 0) = (N+1-i).choose 2 := by
  induction N generalizing i with
  | zero =>
    rw [sum_range_zero,Nat.choose_eq_zero_of_lt (by omega : 0+1-i<2)]
  | succ N ih =>
    rw [sum_range_succ']
    cases i with
    | zero =>
      simp only [Nat.zero_le,if_true,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      have h := ih 0
      simp only [Nat.zero_le,if_true,Nat.sub_zero] at h
      rw [h,Nat.choose_succ_succ (N+1) 1,Nat.choose_one_right,Nat.add_comm]
    | succ i =>
      rw [if_neg (by omega : ¬i+1≤0)]
      simpa only [Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub,
        Nat.add_zero] using ih i

/-- The number of barycentric roots lying at least `i,j,k` from the respective boundaries. -/
theorem threshold_sum (m i j k : ℕ) :
    (∑ a ∈ range (m+1), ∑ b ∈ range (m+1-a),
      if i≤a ∧ j≤b ∧ k≤m-a-b then (1:ℕ) else 0) = (m+2-(i+j+k)).choose 2 := by
  let N := m+1-(j+k)
  have inner (a : ℕ) (ha : a ∈ range (m+1)) :
      (∑ b ∈ range (m+1-a), if i≤a ∧ j≤b ∧ k≤m-a-b then (1:ℕ) else 0) =
        if i≤a then N-a else 0 := by
    have ha' := mem_range.mp ha
    by_cases hi : i≤a
    · simp only [hi,true_and,if_true]
      rw [show m+1-a=(m-a)+1 by omega,inner_threshold]
      dsimp [N]; omega
    · simp [hi]
  rw [sum_congr rfl inner]
  have ext := sum_subset (f:=fun a => if i≤a then N-a else 0)
    (range_mono (show N≤m+1 by dsimp [N]; omega)) (by
      intro a _ hn
      have ha : N≤a := by simpa using hn
      simp [Nat.sub_eq_zero_of_le ha])
  rw [← ext,triangular_tail]
  by_cases fits : j+k≤m+1
  · congr 1; dsimp [N]; omega
  · have hn : N=0 := by dsimp [N]; omega
    rw [hn,Nat.choose_eq_zero_of_lt (by omega : 0+1-i<2),
      Nat.choose_eq_zero_of_lt (by omega : m+2-(i+j+k)<2)]

end Lozenge
