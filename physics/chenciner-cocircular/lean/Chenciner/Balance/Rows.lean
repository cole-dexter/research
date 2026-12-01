/-
Blueprint §D, items D7–D10: the lifted radial rows (16), the balance (17), the torque
balances (18) and the two balance identities (19).

The rows are obtained from one generic statement (`row_zero_gen`, `row_one_gen`) for a kernel `K`
with quadratic decay and a periodisation identity
`∑_m [K(t + mL) + σ K((m+1)L - t)] = H(t)` (`σ = 1`, `K = k`: D3; `σ = -1`, `K = U`: D4).
-/
import Chenciner.Balance.Sums
import Chenciner.Period.Periodised
import Chenciner.Period.Derivative
import Chenciner.Period.SelfImages

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner.Bal

variable {n : ℕ} (c : NormCfg n)

theorem one_le_x {j : Fin n} (hj : j ≠ c.i0) : 1 ≤ c.x j := by
  have h := c.sep j c.i0 0 (Or.inl hj)
  rw [c.x_i0, c.q_i0] at h
  have e : c.x j - 0 + ((0 : ℤ) : ℝ) * c.L = c.x j := by push_cast; ring
  rw [e, abs_of_nonneg (c.x_mem j).1] at h
  exact (le_max_right _ _).trans h

theorem one_lt_x {j : Fin n} (hj0 : j ≠ c.i0) (hj1 : j ≠ c.i1) : 1 < c.x j := by
  have h := c.sep j c.i1 0 (Or.inl hj1)
  rw [c.x_i1] at h
  have e : c.x j - 1 + ((0 : ℤ) : ℝ) * c.L = c.x j - 1 := by push_cast; ring
  have h1 := one_le_x c hj0
  rw [e, abs_of_nonneg (by linarith)] at h
  have h2 := (le_max_right _ _).trans h
  have h3 := c.q_pos c.i1
  linarith

theorem leftT_mk (j : Fin n) (m : ℕ) : c.leftT (j, m) = ((m : ℝ) + 1) * c.L - c.x j := rfl

theorem rightT_i0 (m : ℕ) : c.rightT (c.i0, m) = ((m : ℝ) + 1) * c.L - 1 := by
  simp [NormCfg.rightT, c.x_i0]; ring

theorem rightT_i1 (m : ℕ) : c.rightT (c.i1, m) = ((m : ℝ) + 1) * c.L := by
  simp [NormCfg.rightT, c.x_i1]

theorem rightT_other {j : Fin n} (hj0 : j ≠ c.i0) (hj1 : j ≠ c.i1) (m : ℕ) :
    c.rightT (j, m) = c.x j - 1 + m * c.L := by
  simp [NormCfg.rightT, hj0, hj1]

section generic

variable {K H : ℝ → ℝ} {σ : ℝ}

/-- Splitting a periodisation identity into its two rows. -/
theorem split_period {t L : ℝ} {K : ℝ → ℝ} {σ a : ℝ}
    (hh : HasSum (fun m : ℕ => K (t + m * L) + σ * K (((m : ℝ) + 1) * L - t)) a)
    (hs : Summable (fun m : ℕ => K (((m : ℝ) + 1) * L - t))) :
    Summable (fun m : ℕ => K (t + m * L)) ∧
      a = ∑' m : ℕ, K (t + m * L) + σ * ∑' m : ℕ, K (((m : ℝ) + 1) * L - t) := by
  have hs1 : Summable (fun m : ℕ => K (t + m * L)) := by
    have := hh.summable.sub (hs.mul_left σ)
    exact this.congr fun m => by ring
  refine ⟨hs1, ?_⟩
  rw [← tsum_mul_left, ← hs1.tsum_add (hs.mul_left σ)]
  exact hh.tsum_eq.symm

/-- Removing the anchor from the row `∑_m K(t + mL)`. -/
theorem tsum_shift_one {t L : ℝ} {K : ℝ → ℝ} (hs : Summable (fun m : ℕ => K (t + m * L))) :
    ∑' m : ℕ, K (t + m * L) = K t + ∑' m : ℕ, K (t + ((m : ℝ) + 1) * L) := by
  have h := hs.tsum_eq_zero_add
  simpa using h

theorem row_zero_gen (hK : Dec c.b K)
    (hH : ∀ t, 0 < t → t < c.L →
      HasSum (fun m : ℕ => K (t + m * c.L) + σ * K (((m : ℝ) + 1) * c.L - t)) (H t)) :
    σ * c.Lsum K + c.Rsum (fun t => K (t + 1))
      = ∑ j ∈ Finset.univ.erase c.i0, c.q j * H (c.x j)
        + (σ + 1) * ∑' m : ℕ, K (((m : ℝ) + 1) * c.L) - c.b * K 1 := by
  rw [Lsum_rows c hK, Rsum_rows c (hK.shift c.b_pos)]
  have key : ∀ j, σ * (c.q j * ∑' m : ℕ, K (c.leftT (j, m)))
      + c.q j * ∑' m : ℕ, K (c.rightT (j, m) + 1)
      = (if j = c.i0 then (σ + 1) * ∑' m : ℕ, K (((m : ℝ) + 1) * c.L) else c.q j * H (c.x j))
        - (if j = c.i1 then c.b * K 1 else 0) := by
    intro j
    have hsL := summable_row_L c hK j
    simp only [leftT_mk] at hsL ⊢
    by_cases h0 : j = c.i0
    · subst h0
      rw [if_pos rfl, if_neg c.i0_ne_i1, c.q_i0]
      simp only [rightT_i0, c.x_i0, sub_zero, sub_add_cancel]
      ring
    · rw [if_neg h0]
      by_cases h1 : j = c.i1
      · subst h1
        rw [if_pos rfl]
        simp only [rightT_i1, c.x_i1] at hsL ⊢
        obtain ⟨hs1, hsum⟩ := split_period (hH 1 one_pos (by linarith [c.two_lt_L])) hsL
        rw [hsum, tsum_shift_one hs1]
        have e : (fun m : ℕ => K (((m : ℝ) + 1) * c.L + 1))
            = fun m : ℕ => K (1 + ((m : ℝ) + 1) * c.L) := by
          funext m; rw [add_comm]
        rw [e]
        unfold NormCfg.b
        ring
      · rw [if_neg h1]
        have hx1 := one_lt_x c h0 h1
        obtain ⟨-, hsum⟩ := split_period (hH (c.x j) (by linarith) (c.x_mem j).2) hsL
        simp only [rightT_other c h0 h1]
        have e : (fun m : ℕ => K (c.x j - 1 + (m : ℝ) * c.L + 1))
            = fun m : ℕ => K (c.x j + (m : ℝ) * c.L) := by
          funext m; congr 1; ring
        rw [e, hsum]
        ring
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => key j),
    Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ c.i1, if_pos (Finset.mem_univ _),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c.i0), if_pos rfl]
  have e : ∑ j ∈ Finset.univ.erase c.i0,
      (if j = c.i0 then (σ + 1) * ∑' m : ℕ, K (((m : ℝ) + 1) * c.L) else c.q j * H (c.x j))
      = ∑ j ∈ Finset.univ.erase c.i0, c.q j * H (c.x j) :=
    Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
  rw [e]
  ring

theorem row_one_gen (hσ : σ * σ = 1) (hK : Dec c.b K)
    (hH : ∀ t, 0 < t → t < c.L →
      HasSum (fun m : ℕ => K (t + m * c.L) + σ * K (((m : ℝ) + 1) * c.L - t)) (H t)) :
    c.Rsum K + σ * c.Lsum (fun t => K (t + 1))
      = c.b * ((1 + σ) * ∑' m : ℕ, K (((m : ℝ) + 1) * c.L))
        + ∑ j ∈ Finset.univ.erase c.i1,
            (if j = c.i0 then σ * H 1 - σ * K 1 else c.q j * H (c.x j - 1)) := by
  rw [Rsum_rows c hK, Lsum_rows c (hK.shift c.b_pos)]
  have key : ∀ j, c.q j * ∑' m : ℕ, K (c.rightT (j, m))
      + σ * (c.q j * ∑' m : ℕ, K (c.leftT (j, m) + 1))
      = if j = c.i1 then c.b * ((1 + σ) * ∑' m : ℕ, K (((m : ℝ) + 1) * c.L))
        else (if j = c.i0 then σ * H 1 - σ * K 1 else c.q j * H (c.x j - 1)) := by
    intro j
    have hsR := summable_row_R c hK j
    simp only [leftT_mk]
    by_cases h1 : j = c.i1
    · subst h1
      rw [if_pos rfl]
      simp only [rightT_i1, c.x_i1, sub_add_cancel]
      unfold NormCfg.b
      ring
    · rw [if_neg h1]
      by_cases h0 : j = c.i0
      · subst h0
        rw [if_pos rfl, c.q_i0]
        simp only [rightT_i0, c.x_i0, sub_zero] at hsR ⊢
        obtain ⟨hs1, hsum⟩ := split_period (hH 1 one_pos (by linarith [c.two_lt_L])) hsR
        rw [hsum, tsum_shift_one hs1]
        have e : (fun m : ℕ => K (((m : ℝ) + 1) * c.L + 1))
            = fun m : ℕ => K (1 + ((m : ℝ) + 1) * c.L) := by
          funext m; rw [add_comm]
        rw [e]
        linear_combination (-(∑' m : ℕ, K (((m : ℝ) + 1) * c.L - 1))) * hσ
      · rw [if_neg h0]
        have hx1 := one_lt_x c h0 h1
        simp only [rightT_other c h0 h1] at hsR ⊢
        have hsL' : Summable (fun m : ℕ => K (((m : ℝ) + 1) * c.L - (c.x j - 1))) := by
          have := summable_row_L c (hK.shift c.b_pos) j
          simp only [leftT_mk] at this
          exact this.congr fun m => by congr 1; ring
        obtain ⟨-, hsum⟩ := split_period
          (hH (c.x j - 1) (by linarith) (by linarith [(c.x_mem j).2])) hsL'
        have e : (fun m : ℕ => K (((m : ℝ) + 1) * c.L - c.x j + 1))
            = fun m : ℕ => K (((m : ℝ) + 1) * c.L - (c.x j - 1)) := by
          funext m; congr 1; ring
        rw [e, hsum]
        ring
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => key j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c.i1), if_pos rfl]
  congr 1
  exact Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)

end generic

/-! ### The trigonometric rows of a normalised configuration -/

theorem sin_pos_of_mem {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    0 < Real.sin (Real.pi * t / L) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.pi_pos; positivity
  · rw [div_lt_iff₀ hL]
    exact mul_lt_mul_of_pos_left htL Real.pi_pos

theorem radial_i0 :
    Real.pi / c.L * c.κ = ∑ j ∈ Finset.univ.erase c.i0, c.q j * hper c.L (c.x j) := by
  rw [← c.radial c.i0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h0 := Finset.ne_of_mem_erase hj
  have hs := sin_pos_of_mem c.L_pos (by linarith [one_le_x c h0]) (c.x_mem j).2
  rw [c.x_i0, sub_zero, abs_of_pos hs]
  unfold hper
  ring

theorem radial_i1 :
    Real.pi / c.L * c.κ = ∑ j ∈ Finset.univ.erase c.i1,
      (if j = c.i0 then hper c.L 1 else c.q j * hper c.L (c.x j - 1)) := by
  rw [← c.radial c.i1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := Finset.ne_of_mem_erase hj
  rw [c.x_i1]
  by_cases h0 : j = c.i0
  · subst h0
    rw [if_pos rfl, c.x_i0, c.q_i0]
    have hs := sin_pos_of_mem c.L_pos one_pos (by linarith [c.two_lt_L])
    have e : Real.pi * (0 - 1) / c.L = -(Real.pi * 1 / c.L) := by ring
    rw [e, Real.sin_neg, abs_neg, abs_of_pos hs]
    unfold hper
    ring
  · rw [if_neg h0]
    have hs := sin_pos_of_mem c.L_pos (sub_pos.mpr (one_lt_x c h0 h1))
      (by linarith [(c.x_mem j).2])
    rw [abs_of_pos hs]
    unfold hper
    ring

theorem tangential_i0 : ∑ j ∈ Finset.univ.erase c.i0, c.q j * hperD c.L (c.x j) = 0 := by
  have h := congrArg (fun y => (Real.pi / c.L) ^ 2 * y) (c.tangential c.i0)
  simp only [mul_zero, Finset.mul_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h0 := Finset.ne_of_mem_erase hj
  have hs := sin_pos_of_mem c.L_pos (by linarith [one_le_x c h0]) (c.x_mem j).2
  rw [c.x_i0, sub_zero, abs_of_pos hs]
  unfold hperD
  field_simp

theorem tangential_i1 : ∑ j ∈ Finset.univ.erase c.i1,
    (if j = c.i0 then -hperD c.L 1 else c.q j * hperD c.L (c.x j - 1)) = 0 := by
  have h := congrArg (fun y => (Real.pi / c.L) ^ 2 * y) (c.tangential c.i1)
  simp only [mul_zero, Finset.mul_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := Finset.ne_of_mem_erase hj
  rw [c.x_i1]
  by_cases h0 : j = c.i0
  · subst h0
    rw [if_pos rfl, c.x_i0, c.q_i0]
    have hs := sin_pos_of_mem c.L_pos one_pos (by linarith [c.two_lt_L])
    have e : Real.pi * (0 - 1) / c.L = -(Real.pi * 1 / c.L) := by ring
    rw [e, Real.sin_neg, Real.cos_neg, abs_neg, abs_of_pos hs]
    unfold hperD
    field_simp
  · rw [if_neg h0]
    have hs := sin_pos_of_mem c.L_pos (sub_pos.mpr (one_lt_x c h0 h1))
      (by linarith [(c.x_mem j).2])
    rw [abs_of_pos hs]
    unfold hperD
    field_simp

/-! ### D7–D10 -/

theorem hH_kK : ∀ t, 0 < t → t < c.L →
    HasSum (fun m : ℕ => kK c.L (t + m * c.L) + 1 * kK c.L (((m : ℝ) + 1) * c.L - t))
      (hper c.L t) := fun t ht htL => by
  simpa using Period.hasSum_kK_period c.L_pos ht htL

theorem hH_UK : ∀ t, 0 < t → t < c.L →
    HasSum (fun m : ℕ => UK c.L (t + m * c.L) + (-1) * UK c.L (((m : ℝ) + 1) * c.L - t))
      (hperD c.L t) := fun t ht htL => by
  simpa [sub_eq_add_neg] using Period.hasSum_UK_period c.L_pos ht htL

/-- **D7.** The lifted radial row at the anchor `0` (paper (16)). -/
theorem radial_row_zero :
    Real.pi / c.L * c.κ
      = c.Lsum (kK c.L) + c.Rsum (fun t => kK c.L (t + 1)) + c.b * kK c.L 1 - Sself c.L := by
  have h := row_zero_gen c (dec_kK c.b_pos c.L_pos) (hH_kK c)
  rw [(Period.hasSum_kK_self c.L_pos).tsum_eq, ← radial_i0] at h
  linarith

/-- **D7.** The lifted radial row at the anchor `1` (paper (16)). -/
theorem radial_row_one :
    Real.pi / c.L * c.κ
      = c.Rsum (kK c.L) + c.Lsum (fun t => kK c.L (t + 1)) + kK c.L 1 - c.b * Sself c.L := by
  have h := row_one_gen c (by norm_num) (dec_kK c.b_pos c.L_pos) (hH_kK c)
  rw [(Period.hasSum_kK_self c.L_pos).tsum_eq] at h
  have e : ∑ j ∈ Finset.univ.erase c.i1,
      (if j = c.i0 then 1 * hper c.L 1 - 1 * kK c.L 1 else c.q j * hper c.L (c.x j - 1))
      = Real.pi / c.L * c.κ - kK c.L 1 := by
    rw [radial_i1, ← Finset.sum_erase_add _ _
      (Finset.mem_erase.mpr ⟨c.i0_ne_i1, Finset.mem_univ c.i0⟩),
      ← Finset.sum_erase_add (Finset.univ.erase c.i1) _
      (Finset.mem_erase.mpr ⟨c.i0_ne_i1, Finset.mem_univ c.i0⟩), if_pos rfl, if_pos rfl]
    have : ∀ j ∈ (Finset.univ.erase c.i1).erase c.i0,
        (if j = c.i0 then 1 * hper c.L 1 - 1 * kK c.L 1 else c.q j * hper c.L (c.x j - 1))
        = (if j = c.i0 then hper c.L 1 else c.q j * hper c.L (c.x j - 1)) := fun j hj => by
      rw [if_neg (Finset.ne_of_mem_erase hj), if_neg (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl this]
    ring
  rw [e] at h
  linarith

/-- **D8.** Eq. (17): `𝓛_C - 𝓡_C = (1 - b) D`. -/
theorem balance_C :
    c.Lsum (fun t => kK c.L t - kK c.L (t + 1)) - c.Rsum (fun t => kK c.L t - kK c.L (t + 1))
      = (1 - c.b) * DK c.L := by
  have hk := dec_kK c.b_pos c.L_pos
  rw [Lsum_sub c hk (hk.shift c.b_pos), Rsum_sub c hk (hk.shift c.b_pos)]
  have h0 := radial_row_zero c
  have h1 := radial_row_one c
  unfold DK
  linarith

/-- **D9.** Eq. (18): the torque balance at the anchor `0`. -/
theorem torque_zero :
    c.Lsum (UK c.L) - c.Rsum (fun t => UK c.L (t + 1)) = c.b * UK c.L 1 := by
  have h := row_zero_gen c (dec_UK c.b_pos c.L_pos) (hH_UK c)
  rw [tangential_i0] at h
  linarith

/-- **D9.** Eq. (18): the torque balance at the anchor `1`. -/
theorem torque_one :
    c.Rsum (UK c.L) - c.Lsum (fun t => UK c.L (t + 1)) = UK c.L 1 := by
  have h := row_one_gen c (by norm_num) (dec_UK c.b_pos c.L_pos) (hH_UK c)
  have e : ∑ j ∈ Finset.univ.erase c.i1,
      (if j = c.i0 then (-1) * hperD c.L 1 - (-1) * UK c.L 1 else c.q j * hperD c.L (c.x j - 1))
      = UK c.L 1 := by
    have h2 := tangential_i1 c
    rw [← Finset.sum_erase_add _ _
      (Finset.mem_erase.mpr ⟨c.i0_ne_i1, Finset.mem_univ c.i0⟩), if_pos rfl] at h2 ⊢
    have : ∀ j ∈ (Finset.univ.erase c.i1).erase c.i0,
        (if j = c.i0 then (-1) * hperD c.L 1 - (-1) * UK c.L 1
          else c.q j * hperD c.L (c.x j - 1))
        = (if j = c.i0 then -hperD c.L 1 else c.q j * hperD c.L (c.x j - 1)) := fun j hj => by
      rw [if_neg (Finset.ne_of_mem_erase hj), if_neg (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl this]
    linarith
  rw [e] at h
  linarith

theorem Lsum_AK : c.Lsum (AK c.L)
    = c.Lsum (fun t => kK c.L t - kK c.L (t + 1)) - c.Lsum (fun t => UK c.L (t + 1)) := by
  have hk := dec_kK c.b_pos c.L_pos
  rw [← Lsum_sub c (hk.sub (hk.shift c.b_pos)) ((dec_UK c.b_pos c.L_pos).shift c.b_pos)]
  exact Lsum_congr c fun t ht => Kernels.AK_eq c.L_pos (c.b_pos.trans_le ht)

theorem Rsum_AK : c.Rsum (AK c.L)
    = c.Rsum (fun t => kK c.L t - kK c.L (t + 1)) - c.Rsum (fun t => UK c.L (t + 1)) := by
  have hk := dec_kK c.b_pos c.L_pos
  rw [← Rsum_sub c (hk.sub (hk.shift c.b_pos)) ((dec_UK c.b_pos c.L_pos).shift c.b_pos)]
  exact Rsum_congr c fun t ht => Kernels.AK_eq c.L_pos (c.b_pos.trans_le ht)

theorem Lsum_BK : c.Lsum (BK c.L)
    = c.Lsum (UK c.L) - c.Lsum (fun t => kK c.L t - kK c.L (t + 1)) := by
  have hk := dec_kK c.b_pos c.L_pos
  rw [← Lsum_sub c (dec_UK c.b_pos c.L_pos) (hk.sub (hk.shift c.b_pos))]
  exact Lsum_congr c fun t ht => Kernels.BK_eq c.L_pos (c.b_pos.trans_le ht)

theorem Rsum_BK : c.Rsum (BK c.L)
    = c.Rsum (UK c.L) - c.Rsum (fun t => kK c.L t - kK c.L (t + 1)) := by
  have hk := dec_kK c.b_pos c.L_pos
  rw [← Rsum_sub c (dec_UK c.b_pos c.L_pos) (hk.sub (hk.shift c.b_pos))]
  exact Rsum_congr c fun t ht => Kernels.BK_eq c.L_pos (c.b_pos.trans_le ht)

/-- **D10.** Eq. (19), first balance identity. -/
theorem balance_AB :
    c.Lsum (AK c.L) + c.Rsum (BK c.L) = UK c.L 1 + (1 - c.b) * DK c.L := by
  rw [Lsum_AK, Rsum_BK]
  linarith [balance_C c, torque_one c]

/-- **D10.** Eq. (19), second balance identity. -/
theorem balance_BA :
    c.Lsum (BK c.L) + c.Rsum (AK c.L) = c.b * UK c.L 1 - (1 - c.b) * DK c.L := by
  rw [Lsum_BK, Rsum_AK]
  linarith [balance_C c, torque_zero c]

end Chenciner.Bal
