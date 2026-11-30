import OMAStatements.S_oeis_a123725

/-!
Proof (folding lemma). Let A(t) be the 2 x 2 matrix [[t, 1], [1, 0]], D = diag(1, -1) and
R_N the product of A(b_k) for k = 1, ..., 2^N - 1. Then the (2^N-1)-th convergent is
1 + R_N[1,0] / R_N[0,0]. The partial quotients satisfy b(2^N + j) = -b(2^N - j) for
0 < j < 2^N (same 2-adic valuation, opposite A073089 sign; checked from the closed form
of A073089 via the lowest odd part mod 4), so with A(-t) = -D A(t) D the second half of the
product is -D R_N^T D and R_(N+1) = -R_N A(y) D R_N^T D with y = b(2^N). Tracking
R[0,0]^2, the determinant (-1) and the ratio gives the new term x^(2^(N+1)-1)/(N+2)^s.
-/

namespace OMA.A123725Proof

open OMA.S_oeis_a123725

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

def Am (t : ℝ) : M2 := !![t, 1; 1, 0]

def Dm : M2 := !![1, 0; 0, -1]

def prodR (b : ℕ → ℝ) (lo : ℕ) : ℕ → M2
  | 0 => 1
  | n + 1 => prodR b lo n * Am (b (lo + n))

theorem prodR_one (b : ℕ → ℝ) (lo : ℕ) : prodR b lo 1 = Am (b lo) := by
  simp [prodR]

theorem prodR_cons (b : ℕ → ℝ) (lo n : ℕ) :
    Am (b lo) * prodR b (lo + 1) n = prodR b lo (n + 1) := by
  induction n with
  | zero => simp [prodR]
  | succ n ih =>
    show Am (b lo) * (prodR b (lo + 1) n * Am (b (lo + 1 + n))) =
      prodR b lo (n + 1) * Am (b (lo + (n + 1)))
    rw [← Matrix.mul_assoc, ih, show lo + 1 + n = lo + (n + 1) by omega]

theorem prodR_add (b : ℕ → ℝ) (lo m n : ℕ) :
    prodR b lo (m + n) = prodR b lo m * prodR b (lo + m) n := by
  induction n with
  | zero => simp [prodR]
  | succ n ih =>
    show prodR b lo (m + n) * Am (b (lo + (m + n))) =
      prodR b lo m * (prodR b (lo + m) n * Am (b (lo + m + n)))
    rw [ih, Matrix.mul_assoc, show lo + m + n = lo + (m + n) by omega]

theorem Am_neg (t : ℝ) : Am (-t) = -(Dm * Am t * Dm) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Dm, Matrix.mul_apply, Fin.sum_univ_two]

theorem Am_transpose (t : ℝ) : (Am t).transpose = Am t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Am]

theorem Dm_sq : Dm * Dm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Dm, Matrix.mul_apply, Fin.sum_univ_two]

theorem fold (b : ℕ → ℝ) (K : ℕ) (hsym : ∀ j, 1 ≤ j → j < K → b (K + j) = -b (K - j)) :
    ∀ m, m < K → prodR b (K + 1) m = (-1 : ℝ) ^ m • (Dm * (prodR b (K - m) m).transpose * Dm) := by
  intro m
  induction m with
  | zero => intro _; simp [prodR, Dm_sq]
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have hb : b (K + 1 + m) = -b (K - (m + 1)) := by
      rw [show K + 1 + m = K + (m + 1) by omega]; exact hsym _ (by omega) hm
    have hc : prodR b (K - (m + 1)) (m + 1) = Am (b (K - (m + 1))) * prodR b (K - m) m := by
      have := prodR_cons b (K - (m + 1)) m
      rw [show K - (m + 1) + 1 = K - m by omega] at this
      exact this.symm
    show prodR b (K + 1) m * Am (b (K + 1 + m)) = _
    have key : Dm * (prodR b (K - m) m).transpose * Dm * (Dm * Am (b (K - (m + 1))) * Dm) =
        Dm * ((prodR b (K - m) m).transpose * Am (b (K - (m + 1)))) * Dm := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dm Dm, Dm_sq, Matrix.one_mul]
    rw [h1, hb, Am_neg, hc, Matrix.transpose_mul, Am_transpose, smul_mul_assoc, mul_neg, key,
      pow_succ, mul_neg_one, neg_smul, smul_neg]

theorem conj_formula (R : M2) (y : ℝ) :
    R * Am y * ((-1 : ℝ) • (Dm * R.transpose * Dm)) =
      !![-(R 0 0 ^ 2 * y), R 0 0 * R 1 0 * y - (R 0 0 * R 1 1 - R 0 1 * R 1 0);
        -(R 0 0 * R 1 0 * y + (R 0 0 * R 1 1 - R 0 1 * R 1 0)), R 1 0 ^ 2 * y] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Am, Dm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring

/-! Facts about A073089 and A007814. -/

theorem E_odd (m : ℕ) (hm : m % 2 = 1) : A073089 (m + 1) = if m % 4 = 3 then 1 else 0 := by
  rw [A073089]
  split_ifs <;> first | rfl | omega

theorem E_two_pow (t u : ℕ) (hu : u % 2 = 1) :
    A073089 (2 ^ (t + 1) * u + 1) = if u % 4 = 1 then 1 else 0 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | _ | t
    · rw [show 2 ^ (0 + 1) * u + 1 = 2 * u + 1 by ring, A073089]
      split_ifs <;> first | rfl | omega
    · rw [show 2 ^ (0 + 1 + 1) * u + 1 = 4 * u + 1 by ring, A073089]
      split_ifs <;> first | rfl | omega
    · have h8 : 2 ^ (t + 1 + 1 + 1) * u = 8 * (2 ^ t * u) := by ring
      have hpos : 0 < 2 ^ t * u := Nat.mul_pos (by positivity) (by omega)
      rw [A073089, h8, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      have h4 : (8 * (2 ^ t * u) + 1) / 2 + 1 = 2 ^ (t + 1 + 1) * u + 1 := by
        rw [show 2 ^ (t + 1 + 1) * u = 4 * (2 ^ t * u) by ring]; omega
      rw [h4]
      exact ih (t + 1) (by omega)

theorem E_gen (t w : ℕ) (hw : w % 2 = 1) :
    A073089 (2 ^ t * w + 1) =
      if t = 0 then (if w % 4 = 3 then 1 else 0) else (if w % 4 = 1 then 1 else 0) := by
  rcases t with _ | t
  · simp only [pow_zero, one_mul, if_true]; exact E_odd w hw
  · rw [E_two_pow t w hw]; simp

theorem v_eq (t w : ℕ) (hw : w % 2 = 1) : A007814 (2 ^ t * w) = t := by
  unfold A007814
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

theorem E_le (n : ℕ) : A073089 n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [A073089]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · omega
    · exact ih _ (by omega)

theorem sym_facts (N j : ℕ) (hj1 : 1 ≤ j) (hj : j < 2 ^ N) :
    A007814 (2 ^ N + j) = A007814 (2 ^ N - j) ∧
      A073089 (2 ^ N + j + 1) + A073089 (2 ^ N - j + 1) = 1 := by
  obtain ⟨t, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show j ≠ 0 by omega)
  have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu
  have htN : t < N := by
    have : 2 ^ t < 2 ^ N := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hj
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  obtain ⟨d, rfl⟩ : ∃ d, N = t + d + 1 := ⟨N - t - 1, by omega⟩
  have hP : 2 ^ (t + d + 1) = 2 ^ t * 2 ^ (d + 1) := by rw [← pow_add]; ring_nf
  have hPu : u < 2 ^ (d + 1) := by
    rw [hP] at hj
    exact Nat.lt_of_mul_lt_mul_left hj
  have hP4 : 2 ^ (d + 1) % 4 = 0 ∨ 2 ^ (d + 1) = 2 := by
    rcases d with _ | d
    · right; rfl
    · left; rw [show 2 ^ (d + 1 + 1) = 4 * 2 ^ d by ring]; omega
  have e1 : 2 ^ (t + d + 1) + 2 ^ t * u = 2 ^ t * (2 ^ (d + 1) + u) := by rw [hP]; ring
  have e2 : 2 ^ (t + d + 1) - 2 ^ t * u = 2 ^ t * (2 ^ (d + 1) - u) := by
    rw [hP, mul_tsub]
  rw [e1, e2]
  have w1 : (2 ^ (d + 1) + u) % 2 = 1 := by omega
  have w2 : (2 ^ (d + 1) - u) % 2 = 1 := by omega
  refine ⟨by rw [v_eq _ _ w1, v_eq _ _ w2], ?_⟩
  rw [E_gen _ _ w1, E_gen _ _ w2]
  split_ifs <;> omega

/-! The partial quotients. -/

noncomputable def C (s : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ s

theorem C_pos (s : ℝ) (k : ℕ) : 0 < C s k := Real.rpow_pos_of_pos (by positivity) s

theorem C_zero (s : ℝ) : C s 0 = 1 := by simp [C]

theorem pq_eq (s x : ℝ) (k : ℕ) (hk : k ≠ 0) :
    pq s x k = C s (A007814 k + 1) / C s (A007814 k) ^ 2 * (-1) ^ A073089 (k + 1) / x := by
  unfold pq C
  rw [if_neg hk]
  congr 2
  have h0 : (0 : ℝ) ≤ (A007814 k : ℝ) + 1 := by positivity
  rw [Real.div_rpow (by positivity) (by positivity)]
  congr 1
  · push_cast; ring_nf
  · rw [← Real.rpow_natCast ((A007814 k : ℝ) + 1) 2, ← Real.rpow_mul h0, mul_comm,
      Real.rpow_mul h0, Real.rpow_natCast]

theorem pq_sym (s x : ℝ) (N j : ℕ) (hj1 : 1 ≤ j) (hj : j < 2 ^ N) :
    pq s x (2 ^ N + j) = -pq s x (2 ^ N - j) := by
  obtain ⟨hv, he⟩ := sym_facts N j hj1 hj
  rw [pq_eq s x _ (by omega), pq_eq s x _ (by omega), hv]
  have h1 := E_le (2 ^ N + j + 1)
  have h2 := E_le (2 ^ N - j + 1)
  rcases (by omega : (A073089 (2 ^ N + j + 1) = 0 ∧ A073089 (2 ^ N - j + 1) = 1) ∨
      (A073089 (2 ^ N + j + 1) = 1 ∧ A073089 (2 ^ N - j + 1) = 0)) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rw [ha, hb] <;> ring

theorem pq_pow (s x : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    pq s x (2 ^ N) = -(C s (N + 1) / (C s N ^ 2 * x)) := by
  have h := v_eq N 1 (by norm_num)
  rw [mul_one] at h
  have he : A073089 (2 ^ N + 1) = 1 := by
    have := E_two_pow (N - 1) 1 (by norm_num)
    rw [show N - 1 + 1 = N by omega, mul_one] at this
    rw [this]; rfl
  rw [pq_eq s x _ (by positivity), h, he]
  ring

theorem pq_one (s x : ℝ) : pq s x 1 = C s 1 / x := by
  have h := v_eq 0 1 (by norm_num)
  simp only [pow_zero, mul_one] at h
  have he : A073089 (1 + 1) = 0 := by rw [E_odd 1 (by norm_num)]; rfl
  rw [pq_eq s x 1 (by norm_num), h, he, C_zero]
  ring

theorem pq_zero (s x : ℝ) : pq s x 0 = 1 := by simp [pq]

/-! Convergents as matrix products. -/

theorem mat_pq (s x : ℝ) (k : ℕ) :
    prodR (pq s x) 0 (k + 1) = !![p s x (k + 1), p s x k; q s x (k + 1), q s x k] := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [prodR, Am, p, q]
  | succ k ih =>
    show prodR (pq s x) 0 (k + 1) * Am (pq s x (0 + (k + 1))) = _
    rw [ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Am, Matrix.mul_apply, Fin.sum_univ_two, p, q] <;> ring

noncomputable def S (s x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), x ^ (2 ^ k - 1) / C s k

theorem inv_step (s x : ℝ) (hx : x ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    let R := prodR (pq s x) 1 (2 ^ N - 1)
    (R 0 0 ^ 2 = C s N ^ 2 / x ^ (2 * (2 ^ N - 1)) ∧
      R 0 0 * R 1 1 - R 0 1 * R 1 0 = -1 ∧ 1 + R 1 0 / R 0 0 = S s x N) := by
  induction N, hN using Nat.le_induction with
  | base =>
    intro R
    have hR : R = Am (pq s x 1) := by
      show prodR (pq s x) 1 (2 ^ 1 - 1) = _
      exact prodR_one _ _
    rw [hR, pq_one]
    have hC := C_pos s 1
    refine ⟨?_, ?_, ?_⟩
    · simp [Am]; rw [div_pow]
    · simp [Am]
    · simp [Am, S, Finset.sum_range_succ, C_zero]
  | succ N hN ih =>
    intro R
    obtain ⟨ha2, hdet, hrat⟩ := ih
    set R0 := prodR (pq s x) 1 (2 ^ N - 1) with hR0
    have hpowN : 2 ^ (N + 1) = 2 * 2 ^ N := by ring
    have h1N : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
    have h2N : 2 ^ N = 2 * 2 ^ (N - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hsplit : 2 ^ (N + 1) - 1 = (2 ^ N - 1) + 1 + (2 ^ N - 1) := by omega
    have hfold := fold (pq s x) (2 ^ N) (fun j hj1 hj => pq_sym s x N j hj1 hj) (2 ^ N - 1)
      (by omega)
    rw [show 2 ^ N - (2 ^ N - 1) = 1 by omega] at hfold
    have hodd : Odd (2 ^ N - 1) := ⟨2 ^ (N - 1) - 1, by omega⟩
    rw [hodd.neg_one_pow] at hfold
    have hRe : R = R0 * Am (pq s x (2 ^ N)) * ((-1 : ℝ) • (Dm * R0.transpose * Dm)) := by
      show prodR (pq s x) 1 (2 ^ (N + 1) - 1) = _
      rw [hsplit, prodR_add, prodR_add, prodR_one, show 1 + (2 ^ N - 1) = 2 ^ N by omega,
        show 1 + (2 ^ N - 1 + 1) = 2 ^ N + 1 by omega, hfold]
    have hR : R = _ := hRe.trans (conj_formula R0 (pq s x (2 ^ N)))
    rw [hR]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
    set a := R0 0 0
    set b := R0 0 1
    set c := R0 1 0
    set d := R0 1 1
    set y := pq s x (2 ^ N) with hy
    rw [pq_pow s x N hN] at hy
    have hCN := C_pos s N
    have hCN1 := C_pos s (N + 1)
    have hX : x ^ (2 * (2 ^ N - 1)) ≠ 0 := pow_ne_zero _ hx
    have ha : a ≠ 0 := by
      intro h; rw [h] at ha2
      have : C s N ^ 2 / x ^ (2 * (2 ^ N - 1)) ≠ 0 := by positivity
      exact this (by rw [← ha2]; ring)
    have hyne : y ≠ 0 := by
      rw [hy]; exact neg_ne_zero.mpr (div_ne_zero hCN1.ne' (mul_ne_zero (pow_ne_zero 2 hCN.ne') hx))
    have hexp1 : 2 * (2 ^ (N + 1) - 1) = 2 * (2 * (2 ^ N - 1)) + 2 := by omega
    have hexp2 : 2 ^ (N + 1) - 1 = 2 * (2 ^ N - 1) + 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hexp1, pow_add, pow_mul]
      have : (-(a ^ 2 * y)) ^ 2 = (a ^ 2) ^ 2 * y ^ 2 := by ring
      rw [this, ha2, hy]
      field_simp
      rw [← pow_mul, ← pow_mul, mul_comm]
    · have : -(a ^ 2 * y) * (c ^ 2 * y) - (a * c * y - (a * d - b * c)) *
          -(a * c * y + (a * d - b * c)) = -(a * d - b * c) ^ 2 := by ring
      rw [this, hdet]; norm_num
    · have step : 1 + -(a * c * y + (a * d - b * c)) / -(a ^ 2 * y) =
          (1 + c / a) + (a * d - b * c) / (a ^ 2 * y) := by
        field_simp; ring
      rw [step, hrat, hdet]
      unfold S
      rw [Finset.sum_range_succ (n := N + 1)]
      congr 1
      rw [hexp2, pow_succ x (2 * (2 ^ N - 1)), ha2, hy]
      field_simp

end OMA.A123725Proof

open OMA.S_oeis_a123725 OMA.A123725Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a123725.main := by
  intro s x hx n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [convergent, p, q, pq_zero]
  · obtain ⟨ha2, _, hrat⟩ := inv_step s x hx n hn
    have hm := mat_pq s x (2 ^ n - 1)
    rw [show 2 ^ n - 1 + 1 = 2 ^ n by have := Nat.one_le_two_pow (n := n); omega] at hm
    have hc := prodR_cons (pq s x) 0 (2 ^ n - 1)
    rw [show 2 ^ n - 1 + 1 = 2 ^ n by have := Nat.one_le_two_pow (n := n); omega, hm,
      pq_zero] at hc
    have e00 := congrFun (congrFun hc 0) 0
    have e10 := congrFun (congrFun hc 1) 0
    simp [Am, Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
    unfold convergent
    rw [show 2 ^ n - 1 + 1 = 2 ^ n by have := Nat.one_le_two_pow (n := n); omega, ← e00, ← e10]
    have hS : ∑ k ∈ Finset.range (n + 1), x ^ (2 ^ k - 1) / ((k : ℝ) + 1) ^ s = S s x n := rfl
    rw [hS, ← hrat]
    have h0 : (prodR (pq s x) 1 (2 ^ n - 1)) 0 0 ≠ 0 := by
      intro h
      rw [h] at ha2
      have hC := C_pos s n
      have : C s n ^ 2 / x ^ (2 * (2 ^ n - 1)) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ hC.ne') (pow_ne_zero _ hx)
      exact this (by rw [← ha2]; ring)
    field_simp
