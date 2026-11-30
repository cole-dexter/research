import OMAStatements.S_mo_265784

namespace MO265784Proof
open OMA.S_mo_265784

/-- Sums of lists of length at most j with entries in T0. -/
def R (T0 : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | j + 1 => ((R T0 j) ×ˢ T0).image (fun p => p.1 + p.2)

lemma card_R (T0 : Finset ℕ) : ∀ j, (R T0 j).card ≤ T0.card ^ j
  | 0 => by simp [R]
  | j + 1 => by
    rw [R, pow_succ]
    exact (Finset.card_image_le).trans (by
      rw [Finset.card_product]; exact Nat.mul_le_mul_right _ (card_R T0 j))

lemma zero_mem_R (T0 : Finset ℕ) (h0 : 0 ∈ T0) : ∀ j, 0 ∈ R T0 j
  | 0 => by simp [R]
  | j + 1 => by
    rw [R]; exact Finset.mem_image.2 ⟨(0, 0), Finset.mem_product.2 ⟨zero_mem_R T0 h0 j, h0⟩, rfl⟩

lemma sum_mem_R (T0 : Finset ℕ) (h0 : 0 ∈ T0) :
    ∀ j (l : List ℕ), l.length ≤ j → (∀ y ∈ l, y ∈ T0) → l.sum ∈ R T0 j
  | 0, l, hl, _ => by
    have hl0 : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst hl0; simp [R]
  | j + 1, [], _, _ => by simpa using zero_mem_R T0 h0 (j + 1)
  | j + 1, a :: t, hl, ht => by
    rw [R, List.sum_cons]
    refine Finset.mem_image.2 ⟨(t.sum, a), Finset.mem_product.2 ⟨?_, ht a (by simp)⟩, add_comm _ _⟩
    exact sum_mem_R T0 h0 j t (by simp at hl; omega) (fun y hy => ht y (by simp [hy]))

lemma pow_log_mono {K n : ℕ} (hK : 1 ≤ K) (h : K ≤ n) :
    (K : ℝ) ^ Real.log K ≤ (n : ℝ) ^ Real.log n := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn' : (K : ℝ) ≤ n := by exact_mod_cast h
  calc (K : ℝ) ^ Real.log K ≤ (n : ℝ) ^ Real.log K :=
        Real.rpow_le_rpow (by linarith) hn' (Real.log_nonneg hK')
    _ ≤ (n : ℝ) ^ Real.log n :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (Real.log_le_log (by linarith) hn')

end MO265784Proof

open MO265784Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265784.main) := by
  rintro ⟨h, N₀, hrep⟩
  set K : ℕ := 3 ^ (2 * h + 3) + N₀ + 2 with hKdef
  have h3pos : 0 < 3 ^ (2 * h + 3) := by positivity
  have hK1 : 1 ≤ K := by omega
  have hK2 : 2 ≤ K := by omega
  -- the large real bound
  have hlog : (2 * h + 2 : ℝ) ≤ Real.log K := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    have hle : ((3 ^ (2 * h + 3) : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : 3 ^ (2 * h + 3) ≤ K)
    have := Real.log_le_log (by positivity) hle
    rw [Nat.cast_pow, Real.log_pow] at this
    have hh : (0 : ℝ) ≤ h := by positivity
    push_cast at this
    nlinarith
  have hbig : ((K ^ (2 * h + 2) : ℕ) : ℝ) ≤ (K : ℝ) ^ Real.log K := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK1) (by push_cast; linarith)
  have hfl : K ^ (2 * h + 2) ≤ ⌊(K : ℝ) ^ Real.log K⌋₊ := Nat.le_floor hbig
  -- arithmetic: K^(2h+2) ≥ (K+1)^h + N₀ + 2
  have hpow : (K + 1) ^ h + N₀ + 2 ≤ K ^ (2 * h + 2) := by
    have e1 : (K + 1) ^ (h + 1) ≤ K ^ (2 * h + 2) := by
      rw [show 2 * h + 2 = 2 * (h + 1) by ring, pow_mul]
      exact Nat.pow_le_pow_left (by nlinarith) _
    have e2 : (K + 1) ^ h + N₀ + 2 ≤ (K + 1) ^ (h + 1) := by
      have hp : 1 ≤ (K + 1) ^ h := Nat.one_le_pow _ _ (by omega)
      have hNK : N₀ + 2 ≤ K := by omega
      have hm := Nat.mul_le_mul_right K hp
      rw [pow_succ]; nlinarith
    omega
  set x : ℕ := ⌊(K : ℝ) ^ Real.log K⌋₊ - 1 with hx
  set T0 : Finset ℕ := insert 0 ((Finset.range K).image (fun n : ℕ => ⌊(n : ℝ) ^ Real.log n⌋₊))
  have hT0 : T0.card ≤ K + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := Finset.range K) (f := fun n : ℕ => ⌊(n : ℝ) ^ Real.log n⌋₊)
    simp only [Finset.card_range] at this
    omega
  have hsub : Finset.Icc N₀ x ⊆ R T0 h := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨l, hl, hC, hs⟩ := hrep m hm.1
    rw [← hs]
    refine sum_mem_R T0 (Finset.mem_insert_self _ _) h l hl fun y hy => ?_
    obtain ⟨n, hn1, rfl⟩ := hC y hy
    have hyle : ⌊(n : ℝ) ^ Real.log n⌋₊ ≤ m := hs ▸ List.le_sum_of_mem hy
    have hnK : n < K := by
      by_contra hc
      have := Nat.floor_le_floor (pow_log_mono hK1 (not_lt.1 hc))
      omega
    exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hnK, rfl⟩)
  have hc := (Finset.card_le_card hsub).trans ((card_R T0 h).trans (Nat.pow_le_pow_left hT0 h))
  rw [Nat.card_Icc] at hc
  omega
