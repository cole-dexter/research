/-
Blueprint A10: the extremal-pair normalisation (paper, Section 2, (4)–(7)).  Sorry-free.

`exists_normCfg_oriented` does the work once an anchor `i0`, a neighbour `i1` in the positive
direction at angle `δ ∈ (0, π)` and the separation hypothesis
`m i * δ ≤ m i0 * arcDist (z i) (z j)` (`i ≠ j`) are given; this hypothesis is invariant under
complex conjugation, so `exists_normCfg` only has to choose the extremal pair and the orientation.
-/
import Chenciner.Geometry.Arc

open scoped BigOperators
open Complex

namespace Chenciner

namespace Geom

theorem exists_normCfg_oriented {n : ℕ} {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ}
    (h : IsCCC z m lam) (i0 i1 : Fin n) (δ : ℝ) (hδ : Complex.arg (z i1 / z i0) = δ)
    (hδ0 : 0 < δ) (hδπ : δ < Real.pi)
    (hsep : ∀ i j, i ≠ j → m i * δ ≤ m i0 * arcDist (z i) (z j)) :
    ∃ (c : NormCfg n) (w : ℂ) (a : ℝ), ‖w‖ = 1 ∧ 0 < a ∧ (∀ i, m i = a * c.q i) ∧
      (∀ i, z i = w * exp (2 * Real.pi * I * (c.x i : ℂ) / (c.L : ℂ))) := by
  have hrows := rows_of_angles h (z i0) (h.1 i0)
  obtain ⟨hz, hinj, hm, -⟩ := h
  have hπ := Real.pi_pos
  have h2π := Real.two_pi_pos
  have hz0 : ∀ i, z i ≠ 0 := fun i => ne_zero_of_norm_one (hz i)
  set θ : Fin n → ℝ := fun i => toIcoMod h2π 0 (Complex.arg (z i / z i0)) with hθ
  have hθmem : ∀ i, 0 ≤ θ i ∧ θ i < 2 * Real.pi := by
    intro i
    have := toIcoMod_mem_Ico' h2π (Complex.arg (z i / z i0))
    exact ⟨this.1, this.2⟩
  have hzθ : ∀ i, z i = z i0 * exp (θ i * I) := by
    intro i
    have h1 := toIcoMod_add_toIcoDiv_zsmul h2π 0 (Complex.arg (z i / z i0))
    have h2 : exp ((Complex.arg (z i / z i0) : ℂ) * I) = exp (θ i * I) := by
      rw [← h1]
      simp only [hθ, zsmul_eq_mul]
      push_cast
      rw [add_mul, Complex.exp_add]
      have : ((toIcoDiv h2π 0 (Complex.arg (z i / z i0)) : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) * I
          = (toIcoDiv h2π 0 (Complex.arg (z i / z i0)) : ℤ) * (2 * Real.pi * I) := by ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h3 := Complex.norm_mul_exp_arg_mul_I (z i / z i0)
    rw [norm_div_of_norm_one (hz i0) (hz i), Complex.ofReal_one, one_mul, h2] at h3
    rw [h3, mul_div_cancel₀ _ (hz0 i0)]
  have hθ0 : θ i0 = 0 := by
    simp only [hθ]
    rw [div_self (hz0 i0), Complex.arg_one]
    exact (toIcoMod_eq_self h2π).mpr ⟨le_rfl, by linarith⟩
  have hθ1 : θ i1 = δ := by
    simp only [hθ]
    rw [hδ]
    exact (toIcoMod_eq_self h2π).mpr ⟨hδ0.le, by linarith⟩
  have hi01 : i0 ≠ i1 := by
    intro e; rw [e] at hθ0; linarith
  have hm0 := hm i0
  -- the key estimate: `m i * δ ≤ m i0 * D` whenever some other body is at arc distance `≤ D`
  have key : ∀ i j (k : ℤ), (i ≠ j ∨ k ≠ 0) →
      m i * δ ≤ m i0 * |θ i - θ j + k * (2 * Real.pi)| := by
    intro i j k hk
    by_cases hij : i = j
    · subst hij
      have hk0 : k ≠ 0 := hk.resolve_left (fun h => h rfl)
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h2 : Real.pi ≤ |θ i - θ i + k * (2 * Real.pi)| := by
        rw [sub_self, zero_add, abs_mul, abs_of_pos h2π]
        nlinarith
      obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
        by_cases e : i = i0
        · exact ⟨i1, e ▸ hi01⟩
        · exact ⟨i0, e⟩
      calc m i * δ ≤ m i0 * arcDist (z i) (z j) := hsep i j hj
        _ ≤ m i0 * Real.pi := mul_le_mul_of_nonneg_left (arcDist_le_pi _ _) hm0.le
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm0.le
    · have h1 : z i = z j * exp (((θ i - θ j + k * (2 * Real.pi) : ℝ) : ℂ) * I) := by
        rw [hzθ i, hzθ j]
        push_cast
        rw [add_mul, Complex.exp_add, sub_mul, Complex.exp_sub]
        have : (k : ℂ) * (2 * (Real.pi : ℂ)) * I = k * (2 * Real.pi * I) := by ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have := Complex.exp_ne_zero ((θ j : ℂ) * I)
        field_simp
      have h2 := arcDist_le_abs (hz j) h1
      rw [arcDist_comm' (z j) (z i)] at h2
      exact (hsep i j hij).trans (mul_le_mul_of_nonneg_left h2 hm0.le)
  have hang : ∀ i j, Real.pi * (θ j / δ - θ i / δ) / (2 * Real.pi / δ) = (θ j - θ i) / 2 := by
    intro i j; field_simp
  have hsepF : ∀ (i j : Fin n) (k : ℤ), (i ≠ j ∨ k ≠ 0) →
      max (m i / m i0) (m j / m i0) ≤ |θ i / δ - θ j / δ + k * (2 * Real.pi / δ)| := by
    intro i j k hk
    have e : θ i / δ - θ j / δ + k * (2 * Real.pi / δ) = (θ i - θ j + k * (2 * Real.pi)) / δ := by
      ring
    rw [e, abs_div, abs_of_pos hδ0]
    have h1 := key i j k hk
    have hk' : j ≠ i ∨ -k ≠ 0 := hk.imp (fun h => h.symm) (fun h => neg_ne_zero.mpr h)
    have h2 := key j i (-k) hk'
    have e2 : θ j - θ i + ((-k : ℤ) : ℝ) * (2 * Real.pi) = -(θ i - θ j + k * (2 * Real.pi)) := by
      push_cast; ring
    rw [e2, abs_neg] at h2
    refine max_le ?_ ?_
    · rw [div_le_div_iff₀ hm0 hδ0]; linarith
    · rw [div_le_div_iff₀ hm0 hδ0]; linarith
  have hrad : ∀ i, ∑ j ∈ Finset.univ.erase i,
      m j / m i0 / |Real.sin (Real.pi * (θ j / δ - θ i / δ) / (2 * Real.pi / δ))|
        = 4 * lam / m i0 := by
    intro i
    rw [← (hrows θ hzθ i).1, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hang i j]; ring
  have htan : ∀ i, ∑ j ∈ Finset.univ.erase i,
      m j / m i0 * Real.cos (Real.pi * (θ j / δ - θ i / δ) / (2 * Real.pi / δ)) /
        (Real.sin (Real.pi * (θ j / δ - θ i / δ) / (2 * Real.pi / δ)) *
          |Real.sin (Real.pi * (θ j / δ - θ i / δ) / (2 * Real.pi / δ))|) = 0 := by
    intro i
    have h0 := (hrows θ hzθ i).2
    have : (0 : ℝ) = 0 / m i0 := by simp
    rw [this, ← h0, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hang i j]; ring
  refine ⟨{ L := 2 * Real.pi / δ
            x := fun i => θ i / δ
            q := fun i => m i / m i0
            i0 := i0
            i1 := i1
            κ := 4 * lam / m i0
            two_lt_L := by rw [lt_div_iff₀ hδ0]; linarith
            x_mem := fun i => ⟨div_nonneg (hθmem i).1 hδ0.le,
              div_lt_div_of_pos_right (hθmem i).2 hδ0⟩
            q_pos := fun i => div_pos (hm i) hm0
            x_i0 := by simp [hθ0]
            q_i0 := div_self hm0.ne'
            x_i1 := by rw [hθ1]; exact div_self hδ0.ne'
            sep := hsepF
            radial := hrad
            tangential := htan }, z i0, m i0, hz i0, hm0, fun i => ?_, fun i => ?_⟩
  · show m i = m i0 * (m i / m i0)
    field_simp
  · show z i = z i0 * exp (2 * Real.pi * I * ((θ i / δ : ℝ) : ℂ) / ((2 * Real.pi / δ : ℝ) : ℂ))
    rw [hzθ i]
    congr 2
    have h1 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ0.ne'
    have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    push_cast
    field_simp

/-- **A10.** The extremal-pair normalisation (paper, Section 2, (4)–(7)). -/
theorem exists_normCfg {n : ℕ} (hn : 3 ≤ n) {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ}
    (h : IsCCC z m lam) :
    ∃ (c : NormCfg n) (w : ℂ) (a : ℝ), ‖w‖ = 1 ∧ 0 < a ∧ (∀ i, m i = a * c.q i) ∧
      ((∀ i, z i = w * exp (2 * Real.pi * I * (c.x i : ℂ) / (c.L : ℂ))) ∨
       (∀ i, (starRingEnd ℂ) (z i) = w * exp (2 * Real.pi * I * (c.x i : ℂ) / (c.L : ℂ)))) := by
  have hz := h.1
  have hinj := h.2.1
  have hm := h.2.2.1
  have hne : ∀ i : Fin n, (Finset.univ.erase i).Nonempty := by
    intro i
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  set d : Fin n → ℝ := fun i =>
    (Finset.univ.erase i).inf' (hne i) (fun j => arcDist (z i) (z j)) with hd
  have hd_le : ∀ i j, j ≠ i → d i ≤ arcDist (z i) (z j) := fun i j hj =>
    Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hd_pos : ∀ i, 0 < d i := fun i =>
    (Finset.lt_inf'_iff (hne i)).mpr fun j hj =>
      arcDist_pos (hz i) (hz j) fun e => (Finset.ne_of_mem_erase hj) (hinj e).symm
  have hne0 : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => m i / d i) hne0
  obtain ⟨i1, -, hi1eq⟩ :=
    Finset.exists_mem_eq_inf' (hne i0) (fun j => arcDist (z i0) (z j))
  have hdπ : d i0 < Real.pi := by
    obtain ⟨j, hj, hlt⟩ := exists_arcDist_lt_pi hn hz hinj i0
    exact (hd_le i0 j hj).trans_lt hlt
  have hsep : ∀ i j, i ≠ j → m i * d i0 ≤ m i0 * arcDist (z i) (z j) := by
    intro i j hij
    have h1 := hmax i (Finset.mem_univ i)
    rw [div_le_div_iff₀ (hd_pos i) (hd_pos i0)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hd_le i j hij.symm) (hm i0).le)
  have hφ : |Complex.arg (z i1 / z i0)| = d i0 := hi1eq.symm
  rcases lt_or_ge 0 (Complex.arg (z i1 / z i0)) with hpos | hneg
  · have e : Complex.arg (z i1 / z i0) = d i0 := by rw [← hφ, abs_of_pos hpos]
    obtain ⟨c, w, a, hw, ha, hma, hzc⟩ :=
      exists_normCfg_oriented h i0 i1 (d i0) e (hd_pos i0) hdπ hsep
    exact ⟨c, w, a, hw, ha, hma, Or.inl hzc⟩
  · have e : Complex.arg (z i1 / z i0) = -d i0 := by rw [← hφ, abs_of_nonpos hneg, neg_neg]
    have harg : Complex.arg ((starRingEnd ℂ) (z i1) / (starRingEnd ℂ) (z i0)) = d i0 := by
      rw [← map_div₀, Complex.arg_conj, if_neg (by linarith [Real.pi_pos]), e, neg_neg]
    obtain ⟨c, w, a, hw, ha, hma, hzc⟩ :=
      exists_normCfg_oriented (isCCC_conj h) i0 i1 (d i0) harg (hd_pos i0) hdπ
        (fun i j hij => by rw [arcDist_conj]; exact hsep i j hij)
    exact ⟨c, w, a, hw, ha, hma, Or.inr hzc⟩

end Geom

end Chenciner
