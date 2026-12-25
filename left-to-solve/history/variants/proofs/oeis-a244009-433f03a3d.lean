import OMAStatements.S_oeis_a244009

namespace OMA.P_oeis_a244009
open OMA.S_oeis_a244009 Filter Topology

noncomputable def c (n : ℕ) : ℝ := 1 / ((n : ℝ) * ((n : ℝ) + 1) * 2 ^ n)

noncomputable def E (m k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), c (m + j)

theorem c_pos (n : ℕ) (hn : 1 ≤ n) : 0 < c n := by
  unfold c
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  positivity

theorem E_pos (m k : ℕ) (hm : 1 ≤ m) : 0 < E m k := by
  unfold E
  exact Finset.sum_pos (fun j _ => c_pos _ (by omega)) ⟨0, by simp⟩

theorem E_succ (m k : ℕ) : E m (k + 1) = c m + E (m + 1) k := by
  unfold E
  rw [Finset.sum_range_succ', add_comm, add_zero]
  congr 1
  apply Finset.sum_congr rfl; intro j _; congr 1; ring

theorem ratio (p : ℕ) :
    (3 * ((p + 2 : ℕ) : ℝ) + 1) * c (p + 2) = ((p : ℝ) + 1) * (c (p + 1) + c (p + 2)) := by
  unfold c
  push_cast
  rw [pow_succ, pow_succ]
  field_simp
  ring

theorem tail_eq (k : ℕ) : ∀ p : ℕ, tail k (p + 2) * E (p + 2) k = ((p : ℝ) + 1) * E (p + 1) (k + 1) := by
  induction k with
  | zero =>
    intro p
    have h1 : E (p + 2) 0 = c (p + 2) := by simp [E]
    have h2 : E (p + 1) 1 = c (p + 1) + c (p + 2) := by
      rw [E_succ]; simp [E]
    rw [h1, h2]
    simp only [tail]
    exact ratio p
  | succ k ih =>
    intro p
    have ih' := ih (p + 1)
    have hR := E_pos (p + 3) k (by omega)
    have hE2 := E_pos (p + 2) (k + 1) (by omega)
    have hA : E (p + 2) (k + 1) = c (p + 2) + E (p + 3) k := E_succ _ _
    have hB : E (p + 1) (k + 2) = c (p + 1) + (c (p + 2) + E (p + 3) k) := by
      rw [E_succ, show p + 1 + 1 = p + 2 by ring, E_succ]
    have ht : tail k (p + 1 + 2) = ((p : ℝ) + 2) * E (p + 2) (k + 1) / E (p + 3) k := by
      rw [eq_div_iff hR.ne']
      rw [show p + 1 + 2 = p + 3 by ring] at ih' ⊢
      rw [ih']; push_cast; ring
    have htpos : 0 < tail k (p + 1 + 2) := by rw [ht]; positivity
    have hrat := ratio p
    simp only [tail]
    rw [show p + 2 + 1 = p + 1 + 2 by ring, ht, hB]
    rw [hA] at hE2 ⊢
    push_cast at hrat ⊢
    field_simp
    nlinarith [hrat]

theorem conv_eq (N : ℕ) : conv N = E 1 N := by
  cases N with
  | zero => simp [conv, tail, E, c]; norm_num
  | succ k =>
    have h := tail_eq k 0
    have hR := E_pos 2 k (by omega)
    have hE := E_pos 1 (k + 1) (by omega)
    have hs : E 1 (k + 1) = c 1 + E 2 k := E_succ _ _
    have hc1 : c 1 = 1 / 4 := by simp [c]; norm_num
    have ht : tail k 2 = E 1 (k + 1) / E 2 k := by
      rw [eq_div_iff hR.ne']; simpa using h
    unfold conv
    simp only [tail]
    rw [show 1 + 1 = 2 from rfl, ht]
    rw [hs] at hE ⊢
    rw [hc1] at hE ⊢
    push_cast
    field_simp
    ring

theorem hasSum_c : HasSum (fun j : ℕ => c (1 + j)) (1 - Real.log 2) := by
  have ha := Real.hasSum_pow_div_log_of_abs_lt_one (x := (1 / 2 : ℝ)) (by norm_num [abs_of_pos])
  have hl : -Real.log (1 - 1 / 2) = Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [hl] at ha
  have hs := (hasSum_nat_add_iff' 1).mpr ha
  simp only [Finset.sum_range_one] at hs
  have hd := ha.sub (hs.mul_left 2)
  have hf : ∀ j : ℕ, c (1 + j) = (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1) -
      2 * ((1 / 2) ^ (j + 1 + 1) / (((j + 1 : ℕ) : ℝ) + 1)) := by
    intro j; unfold c; push_cast; simp only [div_pow, one_pow]; field_simp; ring
  convert hd using 1
  · rfl
  · funext j; exact hf j
  · norm_num; ring

end OMA.P_oeis_a244009

open OMA.S_oeis_a244009 in
theorem OMA.solution : type_of% @OMA.S_oeis_a244009.main := by
  have h := (OMA.P_oeis_a244009.hasSum_c.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  refine h.congr ?_
  intro N
  rw [OMA.P_oeis_a244009.conv_eq]
  rfl
