/-
Blueprint §D, item D6' and the bookkeeping tools for the exterior sums `Lsum`, `Rsum` of a
normalised configuration: quadratic decay classes, absolute summability, linearity, and the
decomposition of an exterior sum into its `n` rows.
-/
import Chenciner.Lift
import Chenciner.Kernels.Bounds

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner.Bal

/-- Quadratic decay beyond `b`: `|K t| ≤ C / t²` for `t ≥ b`. -/
def Dec (b : ℝ) (K : ℝ → ℝ) : Prop := ∃ C : ℝ, ∀ t, b ≤ t → |K t| ≤ C / t ^ 2

theorem Dec.add {b : ℝ} {K₁ K₂ : ℝ → ℝ} (h₁ : Dec b K₁) (h₂ : Dec b K₂) :
    Dec b (fun t => K₁ t + K₂ t) := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine ⟨C₁ + C₂, fun t ht => ?_⟩
  have := abs_add_le (K₁ t) (K₂ t)
  have e : (C₁ + C₂) / t ^ 2 = C₁ / t ^ 2 + C₂ / t ^ 2 := by ring
  linarith [h₁ t ht, h₂ t ht]

theorem Dec.const_mul {b : ℝ} {K : ℝ → ℝ} (h : Dec b K) (a : ℝ) : Dec b (fun t => a * K t) := by
  obtain ⟨C, h⟩ := h
  refine ⟨|a| * C, fun t ht => ?_⟩
  rw [abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht) (abs_nonneg a)

theorem Dec.neg {b : ℝ} {K : ℝ → ℝ} (h : Dec b K) : Dec b (fun t => -K t) := by
  simpa using h.const_mul (-1)

theorem Dec.sub {b : ℝ} {K₁ K₂ : ℝ → ℝ} (h₁ : Dec b K₁) (h₂ : Dec b K₂) :
    Dec b (fun t => K₁ t - K₂ t) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem Dec.div_const {b : ℝ} {K : ℝ → ℝ} (h : Dec b K) (a : ℝ) : Dec b (fun t => K t / a) := by
  simpa [div_eq_inv_mul] using h.const_mul a⁻¹

theorem Dec.of_le {b C : ℝ} (hb : 0 < b) {K : ℝ → ℝ}
    (h : ∀ t, 0 < t → 0 ≤ K t ∧ K t ≤ C / t ^ 2) : Dec b K :=
  ⟨C, fun t ht => by
    obtain ⟨h0, h1⟩ := h t (hb.trans_le ht)
    rwa [abs_of_nonneg h0]⟩

/-- Shifting the argument to the right preserves the decay. -/
theorem Dec.shift {b : ℝ} (hb : 0 < b) {K : ℝ → ℝ} (h : Dec b K) : Dec b (fun t => K (t + 1)) := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun t ht => ?_⟩
  have ht0 : 0 < t := hb.trans_le ht
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (h t ht)
    have ht2 : 0 < t ^ 2 := by positivity
    by_contra hneg
    have : C / t ^ 2 < 0 := div_neg_of_neg_of_pos (not_le.mp hneg) ht2
    linarith
  refine (h (t + 1) (by linarith)).trans ?_
  apply div_le_div_of_nonneg_left hC (by positivity)
  nlinarith

theorem dec_kK {b L : ℝ} (hb : 0 < b) (hL : 0 < L) : Dec b (kK L) :=
  Dec.of_le (C := L / 2) hb fun t ht => ⟨Kernels.kK_nonneg hL, by
    have := Kernels.kK_le hL ht
    rwa [div_div]⟩

theorem dec_UK {b L : ℝ} (hb : 0 < b) (hL : 0 < L) : Dec b (UK L) :=
  Dec.of_le (C := 1) hb fun _ ht => ⟨Kernels.UK_nonneg hL, Kernels.UK_le hL ht⟩

theorem dec_AK {b L : ℝ} (hb : 0 < b) (hL : 0 < L) : Dec b (AK L) :=
  Dec.of_le (C := 1) hb fun t ht => ⟨(Kernels.AK_shape hL).2.2 t ht, by
    refine (Kernels.AK_le_AInf hL ht).trans ?_
    unfold AInf
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    nlinarith [sq_nonneg t]⟩

theorem dec_BK {b L : ℝ} (hb : 0 < b) (hL : 0 < L) : Dec b (BK L) :=
  Dec.of_le (C := 1) hb fun t ht => ⟨(Kernels.BK_shape hL).2.2 t ht, by
    refine (Kernels.BK_le_BInf hL ht).trans ?_
    unfold BInf
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    nlinarith [sq_nonneg t]⟩

variable {n : ℕ} (c : NormCfg n)

theorem leftT_lower (p : Fin n × ℕ) : c.b * ((p.2 : ℝ) + 1) / 2 ≤ c.leftT p := by
  have h1 : 1 ≤ c.leftT p := (le_max_right _ _).trans (c.leftT_ge p)
  have hm : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  have hx := (c.x_mem p.1).2
  have hL := c.two_lt_L
  have h2 : (p.2 : ℝ) * c.L ≤ c.leftT p := by unfold NormCfg.leftT; nlinarith
  have h3 : (p.2 : ℝ) * 2 ≤ (p.2 : ℝ) * c.L := mul_le_mul_of_nonneg_left hL.le hm
  have hb := c.b_le_one
  have hb0 := c.b_pos
  nlinarith

theorem rightT_lower (p : Fin n × ℕ) : c.b * ((p.2 : ℝ) + 1) / 2 ≤ c.rightT p := by
  have h1 : c.b ≤ c.rightT p := (le_max_right _ _).trans (c.rightT_ge p)
  have hb := c.b_le_one
  have hb0 := c.b_pos
  rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
  · rw [h0]; norm_num; linarith
  · have hm : (1 : ℝ) ≤ p.2 := by exact_mod_cast hpos
    have hx := (c.x_mem p.1).1
    have hL := c.two_lt_L
    have h2 : (p.2 : ℝ) * c.L - 1 ≤ c.rightT p := by
      unfold NormCfg.rightT
      split_ifs <;> nlinarith
    have h3 : (p.2 : ℝ) * 2 ≤ (p.2 : ℝ) * c.L := mul_le_mul_of_nonneg_left hL.le (by linarith)
    nlinarith

theorem b_le_leftT (p : Fin n × ℕ) : c.b ≤ c.leftT p :=
  c.b_le_one.trans ((le_max_right _ _).trans (c.leftT_ge p))

theorem b_le_rightT (p : Fin n × ℕ) : c.b ≤ c.rightT p :=
  (le_max_right _ _).trans (c.rightT_ge p)

theorem leftT_pos (p : Fin n × ℕ) : 0 < c.leftT p := c.b_pos.trans_le (b_le_leftT c p)
theorem rightT_pos (p : Fin n × ℕ) : 0 < c.rightT p := c.b_pos.trans_le (b_le_rightT c p)

/-- Abstract summability: a source on `Fin n × ℕ` whose distances grow linearly in the second
index is absolutely summable against a kernel with quadratic decay. -/
theorem summable_of_lower {T : Fin n × ℕ → ℝ} (hT : ∀ p, c.b * ((p.2 : ℝ) + 1) / 2 ≤ T p)
    (hTb : ∀ p, c.b ≤ T p) {K : ℝ → ℝ} (hK : Dec c.b K) :
    Summable (fun p => c.srcQ p * K (T p)) := by
  obtain ⟨C, hK⟩ := hK
  have hb0 := c.b_pos
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hK c.b le_rfl)
    have hb2 : 0 < c.b ^ 2 := by positivity
    by_contra hneg
    have : C / c.b ^ 2 < 0 := div_neg_of_neg_of_pos (not_le.mp hneg) hb2
    linarith
  have hs : Summable (fun m : ℕ => 4 * C / c.b ^ 2 * (1 / ((m : ℝ) + 1) ^ 2)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    have h' := h.mul_left (4 * C / c.b ^ 2)
    refine h'.congr fun m => ?_
    push_cast
    rfl
  have hq : Summable (fun j : Fin n => c.q j) := (hasSum_fintype _).summable
  have hprod := hq.mul_of_nonneg hs (fun j => (c.q_pos j).le) (fun m => by positivity)
  refine Summable.of_norm_bounded hprod fun p => ?_
  have hTp : 0 < T p := hb0.trans_le (hTb p)
  have hm : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_mul, NormCfg.srcQ, abs_of_pos (c.q_pos p.1)]
  refine mul_le_mul_of_nonneg_left ((hK _ (hTb p)).trans ?_) (c.q_pos p.1).le
  have h1 : 0 < c.b * ((p.2 : ℝ) + 1) / 2 := by positivity
  have h2 : (c.b * ((p.2 : ℝ) + 1) / 2) ^ 2 ≤ T p ^ 2 := pow_le_pow_left₀ h1.le (hT p) 2
  calc C / T p ^ 2 ≤ C / (c.b * ((p.2 : ℝ) + 1) / 2) ^ 2 :=
        div_le_div_of_nonneg_left hC (by positivity) h2
    _ = 4 * C / c.b ^ 2 * (1 / ((p.2 : ℝ) + 1) ^ 2) := by field_simp; ring

theorem summable_L {K : ℝ → ℝ} (hK : Dec c.b K) : Summable (fun p => c.srcQ p * K (c.leftT p)) :=
  summable_of_lower c (leftT_lower c) (b_le_leftT c) hK

theorem summable_R {K : ℝ → ℝ} (hK : Dec c.b K) : Summable (fun p => c.srcQ p * K (c.rightT p)) :=
  summable_of_lower c (rightT_lower c) (b_le_rightT c) hK

/-- **D6'.** Absolute summability of exterior sums for kernels with `|K(t)| ≤ C t⁻²`. -/
theorem summable_left {K : ℝ → ℝ} {C : ℝ} (hK : ∀ t, c.b ≤ t → |K t| ≤ C / t ^ 2) :
    Summable (fun p => c.srcQ p * K (c.leftT p)) ∧ Summable (fun p => c.srcQ p * K (c.rightT p)) :=
  ⟨summable_L c ⟨C, hK⟩, summable_R c ⟨C, hK⟩⟩

/-! ### Linearity -/

theorem Lsum_congr {K₁ K₂ : ℝ → ℝ} (h : ∀ t, c.b ≤ t → K₁ t = K₂ t) : c.Lsum K₁ = c.Lsum K₂ := by
  unfold NormCfg.Lsum
  exact tsum_congr fun p => by rw [h _ (b_le_leftT c p)]

theorem Rsum_congr {K₁ K₂ : ℝ → ℝ} (h : ∀ t, c.b ≤ t → K₁ t = K₂ t) : c.Rsum K₁ = c.Rsum K₂ := by
  unfold NormCfg.Rsum
  exact tsum_congr fun p => by rw [h _ (b_le_rightT c p)]

theorem Lsum_sub {K₁ K₂ : ℝ → ℝ} (h₁ : Dec c.b K₁) (h₂ : Dec c.b K₂) :
    c.Lsum (fun t => K₁ t - K₂ t) = c.Lsum K₁ - c.Lsum K₂ := by
  unfold NormCfg.Lsum
  rw [← (summable_L c h₁).tsum_sub (summable_L c h₂)]
  exact tsum_congr fun p => by ring

theorem Rsum_sub {K₁ K₂ : ℝ → ℝ} (h₁ : Dec c.b K₁) (h₂ : Dec c.b K₂) :
    c.Rsum (fun t => K₁ t - K₂ t) = c.Rsum K₁ - c.Rsum K₂ := by
  unfold NormCfg.Rsum
  rw [← (summable_R c h₁).tsum_sub (summable_R c h₂)]
  exact tsum_congr fun p => by ring

theorem Lsum_div_const (K : ℝ → ℝ) (a : ℝ) : c.Lsum (fun t => K t / a) = c.Lsum K / a := by
  unfold NormCfg.Lsum
  rw [← tsum_div_const]
  exact tsum_congr fun p => by ring

theorem Rsum_div_const (K : ℝ → ℝ) (a : ℝ) : c.Rsum (fun t => K t / a) = c.Rsum K / a := by
  unfold NormCfg.Rsum
  rw [← tsum_div_const]
  exact tsum_congr fun p => by ring

/-! ### Rows -/

theorem summable_row_L {K : ℝ → ℝ} (hK : Dec c.b K) (j : Fin n) :
    Summable (fun m : ℕ => K (c.leftT (j, m))) := by
  have h := ((summable_L c hK).prod_factor j).mul_left (c.q j)⁻¹
  refine h.congr fun m => ?_
  simp only [NormCfg.srcQ]
  rw [← mul_assoc, inv_mul_cancel₀ (c.q_pos j).ne', one_mul]

theorem summable_row_R {K : ℝ → ℝ} (hK : Dec c.b K) (j : Fin n) :
    Summable (fun m : ℕ => K (c.rightT (j, m))) := by
  have h := ((summable_R c hK).prod_factor j).mul_left (c.q j)⁻¹
  refine h.congr fun m => ?_
  simp only [NormCfg.srcQ]
  rw [← mul_assoc, inv_mul_cancel₀ (c.q_pos j).ne', one_mul]

theorem Lsum_rows {K : ℝ → ℝ} (hK : Dec c.b K) :
    c.Lsum K = ∑ j, c.q j * ∑' m : ℕ, K (c.leftT (j, m)) := by
  unfold NormCfg.Lsum
  rw [(summable_L c hK).tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [NormCfg.srcQ]
  rw [tsum_mul_left]

theorem Rsum_rows {K : ℝ → ℝ} (hK : Dec c.b K) :
    c.Rsum K = ∑ j, c.q j * ∑' m : ℕ, K (c.rightT (j, m)) := by
  unfold NormCfg.Rsum
  rw [(summable_R c hK).tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [NormCfg.srcQ]
  rw [tsum_mul_left]

end Chenciner.Bal
