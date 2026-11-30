import OMAStatements.S_oeis_a368235

namespace A368235Aux
open Polynomial

def K : Set ℂ := {u | u.im = 0 ∧ 0 ≤ u.re ∧ u.re ≤ 1}

lemma K_convex : Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  simp only [K, Set.mem_ofPred_eq] at *
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨by rw [hx.1, hy.1]; ring, by nlinarith, by nlinarith⟩

lemma step (P : ℂ[X]) (hP : ∀ u, P ≠ 0 → P.eval u = 0 → u ∈ K) :
    ∀ u, derivative P ≠ 0 → (derivative P).eval u = 0 → u ∈ K := by
  intro u hd hu
  have hdeg : 0 < P.degree := by
    by_contra h
    push Not at h
    apply hd
    rw [eq_C_of_degree_le_zero h, derivative_C]
  have hP0 : P ≠ 0 := by rintro rfl; simp at hd
  have hsub : P.rootSet ℂ ⊆ K := by
    intro w hw
    rw [mem_rootSet] at hw
    exact hP w hP0 (by simpa using hw.2)
  have hmem : u ∈ P.derivative.rootSet ℂ := by
    rw [mem_rootSet]; exact ⟨hd, by simpa using hu⟩
  exact (convexHull_min hsub K_convex) (rootSet_derivative_subset_convexHull_rootSet hdeg hmem)

lemma iter (n : ℕ) : ∀ k, ∀ u, derivative^[k] (X ^ n * (1 - X) ^ n : ℂ[X]) ≠ 0 →
    (derivative^[k] (X ^ n * (1 - X) ^ n : ℂ[X])).eval u = 0 → u ∈ K := by
  intro k
  induction k with
  | zero =>
    intro u _ hu
    simp only [Function.iterate_zero, id] at hu
    rw [eval_mul, eval_pow, eval_pow, eval_X, eval_sub, eval_one, mul_eq_zero] at hu
    rcases hu with h | h
    · have h0 : u = 0 := (pow_eq_zero_iff'.mp h).1
      subst h0; simp [K]
    · have h1 : 1 - u = 0 := by simpa using (pow_eq_zero_iff'.mp h).1
      have : u = 1 := by linear_combination -h1
      subst this; simp [K]
  | succ k ih =>
    intro u hd hu
    rw [Function.iterate_succ_apply'] at hd hu
    exact step _ ih u hd hu

end A368235Aux

namespace A368235Aux
open Polynomial

lemma legendre_root (n : ℕ) (u : ℂ)
    (hu : ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval u = 0) : u ∈ K := by
  have key := congrArg (Polynomial.map (Int.castRingHom ℂ)) (factorial_mul_shiftedLegendre_eq n)
  rw [Polynomial.map_mul, ← iterate_derivative_map] at key
  simp only [Polynomial.map_natCast, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, map_X] at key
  have hL : (shiftedLegendre n).map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 0) h
    simp [coeff_map, coeff_shiftedLegendre] at this
  apply iter n n u
  · rw [← key]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n) hL
  · rw [← key, eval_mul, hu, mul_zero]

lemma coeffA (n : ℕ) (y : ℂ) :
    ((C y * (X + 1) ^ 2 + X : ℂ[X]) ^ n).coeff n =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * ((2 * j).choose j : ℂ) * y ^ j := by
  rw [add_pow, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show (C y * (X + 1) ^ 2) ^ j * X ^ (n - j) * ((n.choose j : ℕ) : ℂ[X]) =
      C (y ^ j * (n.choose j : ℂ)) * ((X + 1) ^ (2 * j) * X ^ (n - j)) by
    rw [mul_pow, ← pow_mul]
    simp only [map_mul, map_pow, map_natCast]; ring]
  rw [coeff_C_mul, coeff_mul_X_pow', if_pos (Nat.sub_le n j), Nat.sub_sub_self hj',
    coeff_X_add_one_pow]
  ring

lemma coeffB (n : ℕ) (s v : ℂ) :
    ((C v * (X + 1) ^ 2 + C s * (X + 1) : ℂ[X]) ^ n).coeff n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((n + k).choose n : ℂ) * v ^ k * s ^ (n - k) := by
  rw [add_pow, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show (C v * (X + 1) ^ 2) ^ k * (C s * (X + 1)) ^ (n - k) * ((n.choose k : ℕ) : ℂ[X]) =
      C (v ^ k * s ^ (n - k) * (n.choose k : ℂ)) * (X + 1) ^ (n + k) by
    have : n + k = 2 * k + (n - k) := by omega
    rw [this, pow_add, mul_pow, mul_pow, ← pow_mul]
    simp only [map_mul, map_pow, map_natCast]; ring]
  rw [coeff_C_mul, coeff_X_add_one_pow]
  ring

lemma scale (n : ℕ) (l s v y : ℂ) (hl : l ≠ 0) (e1 : l * y = v * l ^ 2)
    (e2 : 2 * l * y + l = s * l + 2 * v * l) (e3 : l * y = s + v) :
    ((C v * (X + 1) ^ 2 + C s * (X + 1) : ℂ[X]) ^ n).coeff n =
      ((C y * (X + 1) ^ 2 + X : ℂ[X]) ^ n).coeff n := by
  have hpoly : C l * (C y * (X + 1) ^ 2 + X) =
      (C v * (X + 1) ^ 2 + C s * (X + 1) : ℂ[X]).comp (C l * X) := by
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp, one_comp]
    have h1 : C l * C y = C v * C l ^ 2 := by rw [← map_mul, ← map_pow, ← map_mul, e1]
    have h2 := congrArg C e2
    simp only [map_add, map_mul, map_ofNat] at h2
    have h3 : C l * C y = C s + C v := by rw [← map_mul, e3, map_add]
    linear_combination X ^ 2 * h1 + X * h2 + h3
  have hA := congrArg (fun p => (p ^ n).coeff n) hpoly
  simp only [mul_pow, ← C_pow, coeff_C_mul, ← pow_comp, comp_C_mul_X_coeff] at hA
  have hln : l ^ n ≠ 0 := pow_ne_zero n hl
  apply mul_left_cancel₀ hln
  first | linear_combination hA | linear_combination -hA

end A368235Aux

open Polynomial

namespace A368235Aux
open Polynomial

lemma Reval (n : ℕ) (z : ℂ) : aeval (-z) (OMA.S_oeis_a368235.R n) =
    ∑ k ∈ Finset.range (n + 1), ((n.factorial : ℂ) * (n.choose k : ℂ) *
      ((2 * n - 2 * k).choose (n - k) : ℂ) * 4 ^ k / 2 ^ n) * (-z) ^ k := by
  simp [OMA.S_oeis_a368235.R, OMA.S_oeis_a368235.T, map_sum]

lemma Srel (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), ((n.factorial : ℂ) * (n.choose k : ℂ) *
      ((2 * n - 2 * k).choose (n - k) : ℂ) * 4 ^ k / 2 ^ n) * (-z) ^ k =
    ((n.factorial : ℂ) / 2 ^ n) * (-4 * z) ^ n *
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * ((2 * j).choose j : ℂ) * (-1 / (4 * z)) ^ j := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  have h1 : k + m + 1 - 1 - k = m := by omega
  have h2 : 2 * (k + m) - 2 * m = 2 * k := by omega
  have h3 : k + m - m = k := by omega
  rw [h1, h2, h3, ← Nat.choose_symm_add (a := k) (b := m)]
  have e : (-4 * z) ^ (k + m) * (-1 / (4 * z)) ^ k = 4 ^ m * (-z) ^ m := by
    rw [add_comm k m, pow_add, mul_assoc, ← mul_pow]
    have : -4 * z * (-1 / (4 * z)) = 1 := by first | (field_simp; ring) | field_simp
    rw [this, one_pow, mul_one, show -4 * z = 4 * -z by ring, mul_pow]
  calc _ = ((k + m).factorial : ℂ) / 2 ^ (k + m) * ((-4 * z) ^ (k + m) * (-1 / (4 * z)) ^ k) *
        ((k + m).choose k : ℂ) * ((2 * k).choose k : ℂ) := by
          rw [e]; ring
    _ = _ := by ring

end A368235Aux

open OMA.S_oeis_a368235 in
theorem OMA.solution : type_of% @OMA.S_oeis_a368235.main := by
  intro n z h
  rw [A368235Aux.Reval] at h
  -- z ≠ 0
  have hz : z ≠ 0 := by
    rintro rfl
    simp [Finset.sum_range_succ'] at h
    rcases h with h | h
    · exact Nat.factorial_ne_zero n h
    · exact absurd h (Nat.choose_pos (by omega)).ne'
  rw [A368235Aux.Srel n z hz] at h
  set y : ℂ := -1 / (4 * z) with hy
  have hS : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * ((2 * j).choose j : ℂ) * y ^ j = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exfalso
      rcases mul_eq_zero.mp h with h | h
      · have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        exact this (by simpa using h)
      · exact pow_ne_zero n (by simpa using hz) h
    · exact h
  have hy0 : y ≠ 0 := by rw [hy]; simpa using hz
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 + 4 * y) (by norm_num : 0 < 2)
  have hys : y = (s ^ 2 - 1) / 4 := by rw [hs]; ring
  have hs1 : s - 1 ≠ 0 := by
    intro h1; apply hy0; rw [hys, show s = 1 by linear_combination h1]; ring
  have hs2 : s + 1 ≠ 0 := by
    intro h1; apply hy0; rw [hys, show s = -1 by linear_combination h1]; ring
  set l : ℂ := (s + 1) / (s - 1) with hl
  set v : ℂ := (s - 1) ^ 2 / 4 with hv
  have hl0 : l ≠ 0 := div_ne_zero hs2 hs1
  have e1 : l * y = v * l ^ 2 := by rw [hl, hv, hys]; field_simp; ring
  have e2 : 2 * l * y + l = s * l + 2 * v * l := by rw [hl, hv, hys]; field_simp; ring
  have e3 : l * y = s + v := by rw [hl, hv, hys]; field_simp; ring
  have hB : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((n + k).choose n : ℂ) * v ^ k *
      s ^ (n - k) = 0 := by
    rw [← A368235Aux.coeffB, A368235Aux.scale n l s v y hl0 e1 e2 e3, A368235Aux.coeffA]; exact hS
  have hs0 : s ≠ 0 := by
    intro hs0
    rw [Finset.sum_eq_single n] at hB
    · simp [hs0, hv] at hB
      exact absurd hB (Nat.choose_pos (by omega)).ne'
    · intro k hk hkn
      have : n - k ≠ 0 := by
        have := Finset.mem_range.mp hk; omega
      simp [hs0, zero_pow this]
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
  set u : ℂ := -v / s with hu
  have hL : ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval u = 0 := by
    have : s ^ n * ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval u =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((n + k).choose n : ℂ) * v ^ k *
          s ^ (n - k) := by
      simp only [shiftedLegendre, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow,
        map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
      rw [show k + m - k = m by omega, hu, div_pow, neg_pow, pow_add]
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
      field_simp
      ring_nf
      rw [mul_comm k 2, pow_mul]; norm_num
    rw [hB] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero n hs0)
  have hK := A368235Aux.legendre_root n u hL
  obtain ⟨huim, hure0, hure1⟩ := hK
  have hsum : s + s⁻¹ = ((2 - 4 * u.re : ℝ) : ℂ) := by
    have hu' : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [huim])
    have : s + s⁻¹ = 2 - 4 * u := by rw [hu, hv]; field_simp; ring
    rw [this]; conv_lhs => rw [hu']
    push_cast; ring
  set c : ℝ := 2 - 4 * u.re with hc
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp only [Complex.add_re, Complex.add_im, Complex.inv_re, Complex.inv_im, Complex.ofReal_re,
    Complex.ofReal_im] at hre him
  have hN : Complex.normSq s ≠ 0 := by simpa using hs0
  have hNpos : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs0
  have hc2 : c * c ≤ 4 := by rw [hc]; nlinarith
  have hN1 : Complex.normSq s = 1 := by
    rw [Complex.normSq_apply] at hre him hN hNpos ⊢
    set a := s.re
    set b := s.im
    have kim : (a * a + b * b) * (b + -b / (a * a + b * b)) = b * (a * a + b * b) - b := by
      rw [mul_add, neg_div, mul_neg, mul_div_cancel₀ _ hN]; ring
    rw [him, mul_zero] at kim
    have hb : b * (a * a + b * b - 1) = 0 := by
      first | linear_combination kim | linear_combination -kim
    rcases mul_eq_zero.mp hb with hb0 | hb1
    · rw [hb0] at hre hNpos ⊢
      have ha : a ≠ 0 := by intro ha; rw [ha] at hNpos; simp at hNpos
      have hN0 : a * a + 0 * 0 ≠ 0 := by simpa [hb0] using hN
      have kre : (a * a + 0 * 0) * (a + a / (a * a + 0 * 0)) = a * (a * a + 0 * 0) + a := by
        rw [mul_add, mul_div_cancel₀ _ hN0]; ring
      rw [hre] at kre
      have h2 : a * a + 1 = c * a := by
        have : a * (a * a + 1 - c * a) = 0 := by
          first | linear_combination kre | linear_combination -kre
        linear_combination (mul_eq_zero.mp this).resolve_left ha
      have h3 : (a * a - 1) ^ 2 ≤ 0 := by
        nlinarith [mul_nonneg (mul_self_nonneg a) (sub_nonneg.mpr hc2)]
      nlinarith [sq_nonneg (a * a - 1)]
    · linear_combination hb1
  have hw1 : Complex.normSq (s ^ 2) = 1 := by rw [map_pow, hN1, one_pow]
  have h1w : 1 - s ^ 2 = z⁻¹ := by rw [hs, hy]; field_simp; ring
  have hzw : z = (1 - s ^ 2)⁻¹ := by rw [h1w, inv_inv]
  rw [Complex.normSq_apply] at hw1
  have hre1 : (1 - s ^ 2).re = 1 - (s ^ 2).re := by simp
  have him1 : (1 - s ^ 2).im = -(s ^ 2).im := by simp
  rw [hzw, Complex.inv_re, Complex.normSq_apply, hre1, him1]
  set p := (s ^ 2).re
  set q := (s ^ 2).im
  have hp : 1 - p ≠ 0 := by
    intro hp
    have hq : q * q = 0 := by nlinarith
    have hq0 : q = 0 := mul_self_eq_zero.mp hq
    have h0 : 1 - s ^ 2 = 0 := Complex.ext (by rw [hre1]; simpa using hp) (by rw [him1]; simp [hq0])
    rw [h0] at h1w
    exact hz (inv_eq_zero.mp h1w.symm)
  have hden : (1 - p) * (1 - p) + -q * -q = 2 * (1 - p) := by linear_combination hw1
  rw [hden]
  field_simp

