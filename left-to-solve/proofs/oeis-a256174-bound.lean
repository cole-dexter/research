import Mathlib

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex

namespace BoomerangProduct

open Finset

variable {ι : Type*} [LinearOrder ι] {s : Finset ι} {w : ι → ℝ}

/-- Second elementary symmetric sum of the weights, indexed by increasing pairs. -/
noncomputable def pairs (s : Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s with i < j, w i * w j

lemma twice_pairs (s : Finset ι) (w : ι → ℝ) :
    2 * pairs s w = ∑ i ∈ s, w i * ((∑ j ∈ s, w j) - w i) := by
  have hrev : pairs s w = ∑ i ∈ s, ∑ j ∈ s with j < i, w i * w j := by
    simp only [pairs, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [mul_comm]))
  rw [two_mul, hrev]
  conv_lhs =>
    lhs
    rw [← hrev]
  rw [pairs, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  calc
    _ = ∑ j ∈ s, (w i * w j - if i = j then w i * w j else 0) := by
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne', h.not_gt]
    _ = _ := by rw [sum_sub_distrib, sum_ite_eq, if_pos hi, ← mul_sum, mul_sub]

/-- The total mass off a largest weight is strictly less than r whenever
the second symmetric sum is less than r(A-r). -/
theorem tail_lt {A B r : ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hA : ∑ i ∈ s, w i = A) (hB : pairs s w ≤ B) (hr : B < r * (A - r))
    {k : ι} (hk : k ∈ s) (hmax : ∀ i ∈ s, w i ≤ w k) :
    A - w k < r := by
  have ha : 0 < A := hA ▸ sum_pos hw ⟨k, hk⟩
  let W := A - w k
  have hid : (∑ i ∈ s, w i * (A - w i)) = 2 * pairs s w := by
    rw [twice_pairs, hA]
  have hsmall : A * W ≤ 2 * B := by
    calc
      A * W = ∑ i ∈ s, w i * W := by rw [← sum_mul, hA]
      _ ≤ ∑ i ∈ s, w i * (A - w i) := by
        exact sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (sub_le_sub_left (hmax i hi) A) (hw i hi).le
      _ ≤ 2 * B := by rw [hid]; linarith
  have hhalf : W < A / 2 := by
    apply lt_of_mul_lt_mul_left _ ha.le
    nlinarith [sq_nonneg (A - 2 * r)]
  have hlarge : W * w k ≤ ∑ i ∈ s.erase k, w i * (A - w i) := by
    have htail : ∑ i ∈ s.erase k, w i = W := by rw [sum_erase_eq_sub hk, hA]
    rw [← htail, sum_mul]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hne, his⟩ := mem_erase.mp hi
    apply mul_le_mul_of_nonneg_left _ (hw i his).le
    rw [← hA, ← sum_erase_eq_sub his]
    exact single_le_sum (fun j hj => (hw j (mem_of_mem_erase hj)).le)
      (mem_erase.mpr ⟨hne.symm, hk⟩)
  have hquad : W * (A - W) ≤ B := by
    rw [sum_erase_eq_sub hk, hid] at hlarge
    have hW : A - W = w k := by unfold W; ring
    rw [hW]
    change W * w k ≤ 2 * pairs s w - w k * W at hlarge
    linarith
  change W < r
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ A - W - r by linarith)]

omit [LinearOrder ι] in
private lemma amgm (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (hs : 0 < s.card) :
    ∏ i ∈ s, w i ≤ ((∑ i ∈ s, w i) / s.card) ^ s.card := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast hs
  have h := Real.geom_mean_le_arith_mean s (fun _ => 1) w
    (fun _ _ => zero_le_one) (by simpa using hp) (fun i hi => (hw i hi).le)
  have h' : (∏ i ∈ s, w i) ^ (s.card : ℝ)⁻¹ ≤ (∑ i ∈ s, w i) / s.card := by
    simpa using h
  have hnonneg := (prod_pos hw).le
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnonneg _) h' s.card
  rwa [Real.rpow_inv_natCast_pow hnonneg hs.ne'] at hpow

/-- The product bound for any number of positive weights at least two. -/
theorem product_bound {A B r : ℝ} (hs : 2 ≤ s.card) (hw : ∀ i ∈ s, 0 < w i)
    (hA : ∑ i ∈ s, w i = A) (hB : pairs s w ≤ B) (hr : B < r * (A - r)) :
    ∏ i ∈ s, w i ≤ A * (r / ((s.card - 1 : ℕ) : ℝ)) ^ (s.card - 1) := by
  obtain ⟨k,hk,hm⟩ := s.exists_max_image w (card_pos.mp (by omega))
  have ht : ∑ i ∈ s.erase k, w i < r := by
    rw [sum_erase_eq_sub hk, hA]
    exact tail_lt hw hA hB hr hk hm
  have hw' (i : ι) (hi : i ∈ s.erase k) := hw i (mem_of_mem_erase hi)
  have hcard : 0 < (s.erase k).card := by rw [card_erase_of_mem hk]; omega
  have hsum := sum_pos hw' (card_pos.mp hcard)
  have hkA : w k ≤ A := by
    rw [← hA]
    exact single_le_sum (fun i hi => (hw i hi).le) hk
  rw [← mul_prod_erase s w hk, ← card_erase_of_mem hk]
  apply mul_le_mul hkA _ (prod_pos hw').le ((hw k hk).le.trans hkA)
  exact (amgm _ _ hw' hcard).trans (pow_le_pow_left₀
    (div_nonneg hsum.le (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right ht.le (Nat.cast_nonneg _)) _)

/-- Exact enclosure of H = N(E-D₄) for the last candidate, b = 104. -/
theorem candidate_104_arithmetic :
    let N : ℝ := (104 * 105)^2
    let L : ℝ := 7032571875 / 6979321856
    let E := N^2 * (L + 1/L - 2 - 83^2/N)
    47686148 < (E - 2307848) * N ∧ (E - 2307848) * N < 47686149 := by
  norm_num

/-- Bound on the high coefficient at b = 104, s = 83.
The m-1 weights are indexed starting at zero. -/
theorem candidate_104 {m : ℕ} (hm : 3 ≤ m) (w : Fin (m - 1) → ℝ)
    (hw : ∀ i, 0 < w i)
    (hA : ∑ i, w i = 2307848 / 83^2)
    (hB : pairs univ w ≤ 47686149 / 83^2) :
    83^2 * (∏ i, w i) ≤
      2307848 * (89 / (4 * ((m - 2 : ℕ) : ℝ))) ^ (m - 2) := by
  have h := product_bound (r := 89 / 4) (by simp; omega) (fun i _ => hw i)
    hA hB (by norm_num)
  rw [card_univ, Fintype.card_fin, show m - 1 - 1 = m - 2 by omega] at h
  calc
    _ ≤ 83^2 * ((2307848 / 83^2) * ((89 / 4) / ((m - 2 : ℕ) : ℝ)) ^ (m - 2)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [div_div]; ring

/-- Integer bound used when enumerating possible products of run lengths. -/
theorem candidate_104_nat {m P : ℕ} (hm : 3 ≤ m) (w : Fin (m - 1) → ℝ)
    (hw : ∀ i, 0 < w i)
    (hA : ∑ i, w i = 2307848 / 83^2)
    (hB : pairs univ w ≤ 47686149 / 83^2)
    (hP : (P : ℝ) = 83^2 * ∏ i, w i) :
    P ≤ (2307848 * 89 ^ (m - 2)) / (4 * (m - 2)) ^ (m - 2) := by
  have h := candidate_104 hm w hw hA hB
  rw [← hP, div_pow, ← mul_div_assoc] at h
  have hm' : 0 < m - 2 := by omega
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  exact_mod_cast (le_div_iff₀ (by positivity)).mp h

/-- The same integer bound, now assuming only the trace coefficient inequalities. -/
theorem candidate_104_trace {m P : ℕ} (hm : 3 ≤ m) (w : Fin (m - 1) → ℝ)
    (hw : ∀ i, 0 < w i)
    (hA : (83 : ℝ)^2 * ∑ i, w i = 2307848)
    (hB :
      let N : ℝ := (104 * 105)^2
      let L : ℝ := 7032571875 / 6979321856
      let E := N^2 * (L + 1/L - 2 - 83^2/N)
      83^2 * pairs univ w ≤ (E - 2307848) * N)
    (hP : (P : ℝ) = 83^2 * ∏ i, w i) :
    P ≤ (2307848 * 89 ^ (m - 2)) / (4 * (m - 2)) ^ (m - 2) := by
  refine candidate_104_nat hm w hw ?_ ?_ hP
  · rw [eq_div_iff (by norm_num), mul_comm]
    exact hA
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    exact le_trans hB candidate_104_arithmetic.2.le

end BoomerangProduct
