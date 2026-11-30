import OMAStatements.S_oeis_a386671

namespace A386671Aux
open OMA.S_oeis_a386671

lemma sq_mod4 (x : ℤ) : x ^ 2 % 4 = if x % 2 = 0 then 0 else 1 := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have e : x ^ 2 % 4 = (x % 4) * (x % 4) % 4 := by rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h <;> rw [e, h] <;> norm_num <;> omega

lemma seg_parity {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : (v.1 + v.2) % 2 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 := sq_mod4 v.1
  have e2 := sq_mod4 v.2
  have ek := sq_mod4 (k : ℤ)
  have hsum : (v.1 ^ 2 + v.2 ^ 2) % 4 = ((k : ℤ) ^ 2) % 4 := by rw [h1]
  rw [Int.add_emod] at hsum
  by_cases a : v.1 % 2 = 0 <;> by_cases b : v.2 % 2 = 0
  · exfalso
    have d1 : (2 : ℤ) ∣ v.1 := Int.dvd_of_emod_eq_zero a
    have d2 : (2 : ℤ) ∣ v.2 := Int.dvd_of_emod_eq_zero b
    have := Int.dvd_coe_gcd d1 d2
    rw [h4] at this
    norm_num at this
  · omega
  · omega
  · exfalso
    rw [if_neg a] at e1
    rw [if_neg b] at e2
    rw [e1, e2] at hsum
    split_ifs at ek <;> omega

lemma odd_sum_length : ∀ l : List ℤ, (∀ x ∈ l, x % 2 = 1) → l.sum % 2 = l.length % 2
  | [], _ => by simp
  | x :: t, h => by
    have ih := odd_sum_length t (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self)
    simp only [List.sum_cons, List.length_cons]
    push_cast
    omega

lemma congr_symm {v w : ℤ × ℤ} (h : Congr v w) : Congr w v := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a.symm, b.symm⟩
  · exact Or.inr ⟨b.symm, a.symm⟩

lemma congr_neg (v : ℤ × ℤ) : Congr v (-v.1, -v.2) := Or.inl ⟨(abs_neg _).symm, (abs_neg _).symm⟩

/-- the key planar lemma -/
lemma quad (a1 a2 b1 b2 w1 w2 x1 x2 K : ℤ)
    (ha : a1 ^ 2 + a2 ^ 2 = K) (hb : b1 ^ 2 + b2 ^ 2 = K) (hw : w1 ^ 2 + w2 ^ 2 = K)
    (hx : x1 ^ 2 + x2 ^ 2 = K) (s1 : w1 + x1 = a1 + b1) (s2 : w2 + x2 = a2 + b2) :
    (a1 + b1 = 0 ∧ a2 + b2 = 0) ∨ (w1 = a1 ∧ w2 = a2) ∨ (w1 = b1 ∧ w2 = b2) := by
  by_cases hs : a1 + b1 = 0 ∧ a2 + b2 = 0
  · exact Or.inl hs
  right
  obtain ⟨d1, rfl⟩ : ∃ d1, w1 = a1 + d1 := ⟨w1 - a1, by ring⟩
  obtain ⟨d2, rfl⟩ : ∃ d2, w2 = a2 + d2 := ⟨w2 - a2, by ring⟩
  obtain rfl : x1 = b1 - d1 := by linarith
  obtain rfl : x2 = b2 - d2 := by linarith
  have E1 : 2 * (a1 * d1 + a2 * d2) + (d1 ^ 2 + d2 ^ 2) = 0 := by linear_combination hw - ha
  have E2 : -2 * (b1 * d1 + b2 * d2) + (d1 ^ 2 + d2 ^ 2) = 0 := by linear_combination hx - hb
  have E4' : 2 * ((a1 + b1) * d1 + (a2 + b2) * d2) = 0 := by linear_combination E1 - E2
  have E4 : (a1 + b1) * d1 + (a2 + b2) * d2 = 0 := by linarith
  have E3 : (a1 + b1) * (a1 - b1) + (a2 + b2) * (a2 - b2) = 0 := by linear_combination ha - hb
  have c1 : (d1 * (a2 - b2) - d2 * (a1 - b1)) * (a1 + b1) = 0 := by
    linear_combination (a2 - b2) * E4 - d2 * E3
  have c2 : (d1 * (a2 - b2) - d2 * (a1 - b1)) * (a2 + b2) = 0 := by
    linear_combination d1 * E3 - (a1 - b1) * E4
  have hcr0 : d1 * (a2 - b2) - d2 * (a1 - b1) = 0 := by
    by_contra hc
    apply hs
    exact ⟨(mul_eq_zero.mp c1).resolve_left hc, (mul_eq_zero.mp c2).resolve_left hc⟩
  have du' : 2 * (d1 * (a1 - b1) + d2 * (a2 - b2) + (d1 ^ 2 + d2 ^ 2)) = 0 := by
    linear_combination E1 + E2
  have du : d1 * (a1 - b1) + d2 * (a2 - b2) = -(d1 ^ 2 + d2 ^ 2) := by linarith
  have key : (d1 ^ 2 + d2 ^ 2) * (((a1 - b1) ^ 2 + (a2 - b2) ^ 2) - (d1 ^ 2 + d2 ^ 2)) = 0 := by
    linear_combination (d1 * (a1 - b1) + d2 * (a2 - b2) - (d1 ^ 2 + d2 ^ 2)) * du +
      (d1 * (a2 - b2) - d2 * (a1 - b1)) * hcr0
  rcases mul_eq_zero.mp key with h0 | h0
  · left
    have q1 := sq_nonneg d1
    have q2 := sq_nonneg d2
    have e1 : d1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have e2 : d2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    subst e1; subst e2
    constructor <;> ring
  · right
    have hz : (d1 + (a1 - b1)) ^ 2 + (d2 + (a2 - b2)) ^ 2 = 0 := by
      linear_combination 2 * du + h0
    have q1 := sq_nonneg (d1 + (a1 - b1))
    have q2 := sq_nonneg (d2 + (a2 - b2))
    have e1 : d1 + (a1 - b1) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have e2 : d2 + (a2 - b2) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    constructor <;> linarith

end A386671Aux

namespace A386671Aux
open OMA.S_oeis_a386671

lemma walk_len {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) : Even l.length ∧ 6 ≤ l.length := by
  obtain ⟨hne, hseg, hpair, hs1, hs2⟩ := h
  have hsum : (l.map (fun v => v.1 + v.2)).sum = 0 := by
    rw [List.sum_map_add, hs1, hs2]; simp
  have hodd := odd_sum_length (l.map (fun v => v.1 + v.2)) (by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact seg_parity (hseg v hv))
  rw [hsum, List.length_map] at hodd
  have hev : l.length % 2 = 0 := by omega
  refine ⟨Nat.even_iff.mpr hev, ?_⟩
  by_contra hlt
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hK : ∀ v ∈ l, v.1 ^ 2 + v.2 ^ 2 = (k : ℤ) ^ 2 := fun v hv => (hseg v hv).1
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  · simp at hpos
  · simp at hev
  · -- length 2
    simp at hs1 hs2 hpair
    apply hpair
    refine Or.inl ⟨?_, ?_⟩
    · rw [show b.1 = -a.1 by linarith, abs_neg]
    · rw [show b.2 = -a.2 by linarith, abs_neg]
  · simp at hev
  · -- length 4
    simp at hs1 hs2 hpair
    obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hpair
    have q := quad a.1 a.2 b.1 b.2 (-c.1) (-c.2) (-d.1) (-d.2) ((k : ℤ) ^ 2)
      (hK a (by simp)) (hK b (by simp)) (by rw [neg_sq, neg_sq]; exact hK c (by simp))
      (by rw [neg_sq, neg_sq]; exact hK d (by simp)) (by linarith) (by linarith)
    rcases q with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · apply hab
      refine Or.inl ⟨?_, ?_⟩
      · rw [show b.1 = -a.1 by linarith, abs_neg]
      · rw [show b.2 = -a.2 by linarith, abs_neg]
    · apply hac
      refine Or.inl ⟨?_, ?_⟩
      · rw [show c.1 = -a.1 by linarith, abs_neg]
      · rw [show c.2 = -a.2 by linarith, abs_neg]
    · apply hbc
      refine Or.inl ⟨?_, ?_⟩
      · rw [show c.1 = -b.1 by linarith, abs_neg]
      · rw [show c.2 = -b.2 by linarith, abs_neg]
  · apply hlt; simp only [List.length_cons] at hev ⊢; omega

lemma sq_mod2 (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have e : x ^ 2 % 2 = (x % 2) * (x % 2) % 2 := by rw [pow_two, Int.mul_emod]
  rcases h with h | h <;> rw [e, h] <;> norm_num

lemma k_odd {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : k % 2 = 1 := by
  have hp := seg_parity h
  have e : ((k : ℤ) ^ 2) % 2 = 1 := by
    rw [← h.1, Int.add_emod, sq_mod2, sq_mod2, ← Int.add_emod, hp]
  rw [sq_mod2] at e
  omega

lemma prime_mod4 {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) {p : ℕ} (hp : p.Prime) (hpk : p ∣ k) :
    p % 4 = 1 := by
  have hk := k_odd h
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have := Fact.mk hp
  obtain ⟨h1, -, -, h4⟩ := h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hkz : ((k : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact hpk
  have hv2 : ((v.2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have d2 : (p : ℤ) ∣ v.2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have dk : (p : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr hpk
    have d1sq : (p : ℤ) ∣ v.1 ^ 2 := by
      have : v.1 ^ 2 = (k : ℤ) ^ 2 - v.2 ^ 2 := by linarith
      rw [this]
      exact dvd_sub (dvd_pow dk (by norm_num)) (dvd_pow d2 (by norm_num))
    have d1 : (p : ℤ) ∣ v.1 := hpZ.dvd_of_dvd_pow d1sq
    have := Int.dvd_coe_gcd d1 d2
    rw [h4] at this
    have : (p : ℤ) ∣ 1 := by exact_mod_cast this
    exact hpZ.not_dvd_one this
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(v.1 : ZMod p) * (v.2 : ZMod p)⁻¹, ?_⟩
    have e : ((v.1 : ℤ) : ZMod p) ^ 2 + ((v.2 : ℤ) : ZMod p) ^ 2 = 0 := by
      have := congrArg (fun z : ℤ => (z : ZMod p)) h1
      push_cast at this
      rw [this]
      have hk0 : ((k : ℕ) : ZMod p) = 0 := by rw [ZMod.natCast_eq_zero_iff]; exact hpk
      rw [hk0]; ring
    have e2 : ((v.1 : ℤ) : ZMod p) ^ 2 = -((v.2 : ℤ) : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_left e
    field_simp
    linear_combination -e2
  have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  rcases hp.eq_two_or_odd' with h2 | ho
  · exact absurd h2 hp2
  · obtain ⟨m, hm⟩ := ho
    omega

end A386671Aux

namespace A386671Aux
open OMA.S_oeis_a386671

/-- Natural-number data of a segment. -/
lemma seg_nat {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) :
    v.1.natAbs ^ 2 + v.2.natAbs ^ 2 = k ^ 2 ∧ Nat.Coprime v.1.natAbs v.2.natAbs ∧
      0 < v.1.natAbs ∧ 0 < v.2.natAbs ∧ Nat.Coprime v.2.natAbs k := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : v.1.natAbs ^ 2 + v.2.natAbs ^ 2 = k ^ 2 := by
    have : ((v.1.natAbs ^ 2 + v.2.natAbs ^ 2 : ℕ) : ℤ) = ((k ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]; exact h1
    exact_mod_cast this
  refine ⟨e, h4, Int.natAbs_pos.mpr h2, Int.natAbs_pos.mpr h3, ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hpB hpk
  have hA : p ∣ v.1.natAbs ^ 2 := by
    have : v.1.natAbs ^ 2 = k ^ 2 - v.2.natAbs ^ 2 := by omega
    rw [this]
    exact Nat.dvd_sub (dvd_pow hpk (by norm_num)) (dvd_pow hpB (by norm_num))
  have hA' : p ∣ v.1.natAbs := hp.dvd_of_dvd_pow hA
  have := Nat.dvd_gcd hA' hpB
  rw [show Nat.gcd v.1.natAbs v.2.natAbs = 1 from h4] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- The root of `-1` attached to a segment. -/
noncomputable def r (N : ℕ) (v : ℤ × ℤ) : ZMod N :=
  (v.1.natAbs : ZMod N) * (v.2.natAbs : ZMod N)⁻¹

lemma r_sq {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : (r (k ^ 2) v) ^ 2 = -1 := by
  obtain ⟨e, -, -, -, hc⟩ := seg_nat h
  have hu : (v.2.natAbs : ZMod (k ^ 2)) * (v.2.natAbs : ZMod (k ^ 2))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ (Nat.Coprime.pow_right 2 hc)
  have hz : (v.1.natAbs : ZMod (k ^ 2)) ^ 2 + (v.2.natAbs : ZMod (k ^ 2)) ^ 2 = 0 := by
    have := congrArg (fun z : ℕ => (z : ZMod (k ^ 2))) e
    push_cast at this
    rw [this]
    have h0 := ZMod.natCast_self (k ^ 2)
    push_cast at h0
    exact h0
  have hA : (v.1.natAbs : ZMod (k ^ 2)) ^ 2 = -(v.2.natAbs : ZMod (k ^ 2)) ^ 2 :=
    eq_neg_of_add_eq_zero_left hz
  unfold r
  rw [mul_pow, hA]
  have : (v.2.natAbs : ZMod (k ^ 2)) ^ 2 * ((v.2.natAbs : ZMod (k ^ 2))⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, hu, one_pow]
  linear_combination -this

lemma lt_of_sq {A B N : ℕ} (hA : A ^ 2 < N) (hB : B ^ 2 < N) : A * B < N := by
  by_contra h
  push Not at h
  have : N * N ≤ (A * B) * (A * B) := Nat.mul_le_mul h h
  nlinarith

lemma pair_eq {k : ℕ} {v w : ℤ × ℤ} (hv : IsSeg k v) (hw : IsSeg k w)
    (h : r (k ^ 2) v = r (k ^ 2) w) : v.1.natAbs = w.1.natAbs ∧ v.2.natAbs = w.2.natAbs := by
  obtain ⟨ev, cv, pav, pbv, hcv⟩ := seg_nat hv
  obtain ⟨ew, cw, paw, pbw, hcw⟩ := seg_nat hw
  set A := v.1.natAbs; set B := v.2.natAbs; set C := w.1.natAbs; set D := w.2.natAbs
  set N := k ^ 2
  have huB : (B : ZMod N) * (B : ZMod N)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ (Nat.Coprime.pow_right 2 hcv)
  have huD : (D : ZMod N) * (D : ZMod N)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ (Nat.Coprime.pow_right 2 hcw)
  unfold r at h
  have hz : ((A * D : ℕ) : ZMod N) = ((C * B : ℕ) : ZMod N) := by
    push_cast
    calc (A : ZMod N) * D = (A * (B : ZMod N)⁻¹) * (B * D) := by
          linear_combination (-(A : ZMod N) * D) * huB
      _ = (C * (D : ZMod N)⁻¹) * (B * D) := by rw [h]
      _ = C * B := by linear_combination ((C : ZMod N) * B) * huD
  rw [ZMod.natCast_eq_natCast_iff'] at hz
  have q1 : 0 < A ^ 2 := by positivity
  have q2 : 0 < B ^ 2 := by positivity
  have q3 : 0 < C ^ 2 := by positivity
  have q4 : 0 < D ^ 2 := by positivity
  have hA2 : A ^ 2 < N := by omega
  have hB2 : B ^ 2 < N := by omega
  have hC2 : C ^ 2 < N := by omega
  have hD2 : D ^ 2 < N := by omega
  rw [Nat.mod_eq_of_lt (lt_of_sq hA2 hD2), Nat.mod_eq_of_lt (lt_of_sq hC2 hB2)] at hz
  have h1 : A ∣ C := cv.dvd_of_dvd_mul_right ⟨D, by rw [hz]⟩
  have h2 : C ∣ A := cw.dvd_of_dvd_mul_right ⟨B, by rw [← hz]⟩
  have hAC : A = C := Nat.dvd_antisymm h1 h2
  refine ⟨hAC, ?_⟩
  rw [hAC] at hz
  exact (Nat.eq_of_mul_eq_mul_left paw hz).symm

lemma pair_swap {k : ℕ} {v w : ℤ × ℤ} (hv : IsSeg k v) (hw : IsSeg k w)
    (h : r (k ^ 2) v = -r (k ^ 2) w) : v.1.natAbs = w.2.natAbs ∧ v.2.natAbs = w.1.natAbs := by
  obtain ⟨ev, cv, pav, pbv, hcv⟩ := seg_nat hv
  obtain ⟨ew, cw, paw, pbw, hcw⟩ := seg_nat hw
  set A := v.1.natAbs; set B := v.2.natAbs; set C := w.1.natAbs; set D := w.2.natAbs
  set N := k ^ 2
  have huB : (B : ZMod N) * (B : ZMod N)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ (Nat.Coprime.pow_right 2 hcv)
  have huD : (D : ZMod N) * (D : ZMod N)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ (Nat.Coprime.pow_right 2 hcw)
  unfold r at h
  have hz : ((A * D + C * B : ℕ) : ZMod N) = 0 := by
    push_cast
    calc (A : ZMod N) * D + C * B = (A * (B : ZMod N)⁻¹) * (B * D) + C * B := by
          linear_combination (-(A : ZMod N) * D) * huB
      _ = (-(C * (D : ZMod N)⁻¹)) * (B * D) + C * B := by rw [h]
      _ = 0 := by linear_combination (-(C : ZMod N) * B) * huD
  rw [ZMod.natCast_eq_zero_iff] at hz
  have q1 : 0 < A ^ 2 := by positivity
  have q2 : 0 < B ^ 2 := by positivity
  have q3 : 0 < C ^ 2 := by positivity
  have q4 : 0 < D ^ 2 := by positivity
  have hA2 : A ^ 2 < N := by omega
  have hB2 : B ^ 2 < N := by omega
  have hC2 : C ^ 2 < N := by omega
  have hD2 : D ^ 2 < N := by omega
  have s1 := lt_of_sq hA2 hD2
  have s2 := lt_of_sq hC2 hB2
  obtain ⟨c, hc⟩ := hz
  have hpos : 0 < A * D := Nat.mul_pos pav pbw
  have hc1 : c = 1 := by
    rcases Nat.lt_or_ge c 2 with h2 | h2
    · interval_cases c
      · omega
      · rfl
    · exfalso
      have : N * 2 ≤ N * c := Nat.mul_le_mul_left _ h2
      omega
  rw [hc1, mul_one] at hc
  -- Brahmagupta
  have brah : ((A * C : ℤ) - B * D) ^ 2 = 0 := by
    have e1 : ((A : ℤ) ^ 2 + B ^ 2) * (C ^ 2 + D ^ 2) = (A * D + C * B) ^ 2 + (A * C - B * D) ^ 2 := by ring
    have ev' : ((A : ℤ) ^ 2 + B ^ 2) = N := by exact_mod_cast ev
    have ew' : ((C : ℤ) ^ 2 + D ^ 2) = N := by exact_mod_cast ew
    have hc' : ((A : ℤ) * D + C * B) = N := by exact_mod_cast hc
    rw [ev', ew', hc'] at e1
    linarith
  have hACBD : A * C = B * D := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp brah
    have : (A : ℤ) * C = B * D := by linarith
    exact_mod_cast this
  have h1 : A ∣ D := cv.dvd_of_dvd_mul_left ⟨C, by rw [← hACBD]⟩
  have h2 : D ∣ A := (Nat.Coprime.symm cw).dvd_of_dvd_mul_left ⟨B, by rw [mul_comm D B, ← hACBD]; ring⟩
  have hAD : A = D := Nat.dvd_antisymm h1 h2
  refine ⟨hAD, ?_⟩
  rw [hAD, mul_comm B D] at hACBD
  exact (Nat.eq_of_mul_eq_mul_left pbw hACBD).symm

end A386671Aux

namespace A386671Aux
open OMA.S_oeis_a386671

/-- Roots of `-1` modulo an odd prime power: at most two, `x` and `-x`. -/
lemma pp_two_aux {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e) (x y : ZMod (p ^ e))
    (hx : x ^ 2 = -1) (hy : y ^ 2 = -1) : x = y ∨ x = -y := by
  obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨Y, rfl⟩ := ZMod.intCast_surjective y
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcast : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ e := by push_cast; ring
  have hprod : ((p ^ e : ℕ) : ℤ) ∣ (X - Y) * (X + Y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination hx - hy
  rw [hcast] at hprod
  have hX : ¬ (p : ℤ) ∣ X := by
    intro hd
    have h1 : ((p ^ e : ℕ) : ℤ) ∣ X ^ 2 + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hx]; ring
    rw [hcast] at h1
    have h2 : (p : ℤ) ∣ X ^ 2 + 1 := (dvd_pow_self (p : ℤ) (by omega)).trans h1
    have h3 : (p : ℤ) ∣ X ^ 2 := dvd_pow hd (by norm_num)
    have : (p : ℤ) ∣ 1 := by
      have := dvd_sub h2 h3
      simpa using this
    exact hpZ.not_dvd_one this
  by_cases hplus : (p : ℤ) ∣ X + Y
  · right
    have hminus : ¬ (p : ℤ) ∣ X - Y := by
      intro hm
      have h2X : (p : ℤ) ∣ 2 * X := by
        have := dvd_add hplus hm
        have e2 : X + Y + (X - Y) = 2 * X := by ring
        rwa [e2] at this
      rcases hpZ.dvd_or_dvd h2X with h2 | h2
      · have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h2
        have : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
        have : (p : ℤ) = 2 := by omega
        exact hp2 (by exact_mod_cast this)
      · exact hX h2
    have hcop : IsCoprime ((p : ℤ) ^ e) (X - Y) :=
      ((hpZ.irreducible.coprime_iff_not_dvd).mpr hminus).pow_left
    have hd : (p : ℤ) ^ e ∣ X + Y := hcop.dvd_of_dvd_mul_left hprod
    rw [← hcast] at hd
    have : ((X + Y : ℤ) : ZMod (p ^ e)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    push_cast at this
    linear_combination this
  · left
    have hcop : IsCoprime ((p : ℤ) ^ e) (X + Y) :=
      ((hpZ.irreducible.coprime_iff_not_dvd).mpr hplus).pow_left
    have hd : (p : ℤ) ^ e ∣ X - Y := hcop.dvd_of_dvd_mul_right hprod
    rw [← hcast] at hd
    have : ((X - Y : ℤ) : ZMod (p ^ e)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    push_cast at this
    linear_combination this

lemma pp_two {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e) :
    Nat.card {x : ZMod (p ^ e) // x ^ 2 = -1} ≤ 2 := by
  by_cases hne : Nonempty {x : ZMod (p ^ e) // x ^ 2 = -1}
  · obtain ⟨x0⟩ := hne
    have hinj : Function.Injective (fun y : {x : ZMod (p ^ e) // x ^ 2 = -1} => decide (y.1 = x0.1)) := by
      intro y z hyz
      simp only at hyz
      apply Subtype.ext
      by_cases hy : y.1 = x0.1
      · have hz : z.1 = x0.1 := by simpa [hy] using hyz.symm
        rw [hy, hz]
      · have hz : z.1 ≠ x0.1 := by
          intro hz; apply hy; simpa [hz] using hyz
        have h1 := (pp_two_aux hp hp2 he y.1 x0.1 y.2 x0.2).resolve_left hy
        have h2 := (pp_two_aux hp hp2 he z.1 x0.1 z.2 x0.2).resolve_left hz
        rw [h1, h2]
    have := Nat.card_le_card_of_injective _ hinj
    simpa using this
  · rw [not_nonempty_iff] at hne
    simp

lemma card_mul {a b : ℕ} (hab : Nat.Coprime a b) :
    Nat.card {x : ZMod (a * b) // x ^ 2 = -1} =
      Nat.card {x : ZMod a // x ^ 2 = -1} * Nat.card {x : ZMod b // x ^ 2 = -1} := by
  let e := ZMod.chineseRemainder hab
  have e1 : {x : ZMod (a * b) // x ^ 2 = -1} ≃ {y : ZMod a × ZMod b // y ^ 2 = -1} :=
    Equiv.subtypeEquiv e.toEquiv (fun x => by
      constructor
      · intro hx
        show e x ^ 2 = -1
        rw [← map_pow, hx, map_neg, map_one]
      · intro hx
        change e x ^ 2 = -1 at hx
        apply e.injective
        rw [map_pow, hx, map_neg, map_one])
  have e2 : {y : ZMod a × ZMod b // y ^ 2 = -1} ≃
      {y : ZMod a × ZMod b // y.1 ^ 2 = -1 ∧ y.2 ^ 2 = -1} :=
    Equiv.subtypeEquivRight (fun y => by
      constructor
      · intro h
        exact ⟨by simpa using congrArg Prod.fst h, by simpa using congrArg Prod.snd h⟩
      · rintro ⟨h1, h2⟩
        exact Prod.ext (by simpa using h1) (by simpa using h2))
  rw [Nat.card_congr (e1.trans (e2.trans (Equiv.subtypeProdEquivProd (p := fun u : ZMod a => u ^ 2 = -1) (q := fun u : ZMod b => u ^ 2 = -1)))), Nat.card_prod]

theorem countR : ∀ N : ℕ, N % 2 = 1 →
    Nat.card {x : ZMod N // x ^ 2 = -1} ≤ 2 ^ N.primeFactors.card := by
  intro N
  induction N using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro hodd
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      omega
    rw [Nat.primeFactors_prime_pow (by omega) hp]
    simpa using pp_two (e := n) hp hp2 hn
  | zero => intro h; simp at h
  | one =>
    intro _
    simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero]
    have := Finite.card_subtype_le (fun x : ZMod 1 => x ^ 2 = -1)
    rw [Nat.card_zmod] at this
    exact this
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    have ho := Nat.odd_mul.mp (Nat.odd_iff.mpr hodd)
    have ha' : a % 2 = 1 := Nat.odd_iff.mp ho.1
    have hb' : b % 2 = 1 := Nat.odd_iff.mp ho.2
    rw [card_mul hab, Nat.Coprime.primeFactors_mul hab,
      Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hab), pow_add]
    exact Nat.mul_le_mul (iha ha') (ihb hb')

end A386671Aux

namespace A386671Aux
open OMA.S_oeis_a386671

lemma absnat (x y : ℤ) (h : x.natAbs = y.natAbs) : |x| = |y| := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, h]

theorem part1 : ∀ k : ℕ, IsTerm k →
    (∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 1) ∧ 4 ≤ k.primeFactors.card := by
  intro k ⟨l, hl⟩
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil l hl.1
  have hseg := hl.2.1
  refine ⟨fun p hp hpk => prime_mod4 (hseg v hv) hp hpk, ?_⟩
  have hlen := (walk_len hl).2
  have hk := k_odd (hseg v hv)
  have hN : (k ^ 2) % 2 = 1 := by rw [Nat.pow_mod, hk]
  have hkpos : 0 < k ^ 2 := by omega
  haveI : NeZero (k ^ 2) := ⟨by omega⟩
  haveI hsym : Std.Symm (fun a b : ℤ × ℤ => ¬ Congr a b) := ⟨fun a b h h' => h (congr_symm h')⟩
  have hall : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ¬ Congr a b := hl.2.2.1.forall
  have hpw : l.Pairwise (fun a b => ¬ Congr a b) := hl.2.2.1
  have n1 : (l.map (r (k ^ 2))).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hpw.imp_of_mem (fun {a b} ha hb hab heq => hab ?_)
    obtain ⟨e1, e2⟩ := pair_eq (hseg a ha) (hseg b hb) heq
    exact Or.inl ⟨absnat _ _ e1, absnat _ _ e2⟩
  have n2 : (l.map (fun v => -r (k ^ 2) v)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hpw.imp_of_mem (fun {a b} ha hb hab heq => hab ?_)
    obtain ⟨e1, e2⟩ := pair_eq (hseg a ha) (hseg b hb) (neg_inj.mp heq)
    exact Or.inl ⟨absnat _ _ e1, absnat _ _ e2⟩
  have hdisj : ∀ x ∈ l.map (r (k ^ 2)), ∀ y ∈ l.map (fun v => -r (k ^ 2) v), x ≠ y := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    obtain ⟨e1, e2⟩ := pair_swap (hseg a ha) (hseg b hb) hxy
    by_cases hab : a = b
    · subst hab
      obtain ⟨ev, -⟩ := seg_nat (hseg a ha)
      rw [e1] at ev
      have : (2 * a.2.natAbs ^ 2) % 2 = 0 := by simp
      rw [show 2 * a.2.natAbs ^ 2 = a.2.natAbs ^ 2 + a.2.natAbs ^ 2 by ring, ev] at this
      omega
    · exact hall a ha b hb hab (Or.inr ⟨absnat _ _ e1, absnat _ _ e2⟩)
  have hnd : (l.map (r (k ^ 2)) ++ l.map (fun v => -r (k ^ 2) v)).Nodup := by
    rw [List.nodup_append]
    exact ⟨n1, n2, hdisj⟩
  have hsub : (l.map (r (k ^ 2)) ++ l.map (fun v => -r (k ^ 2) v)).toFinset ⊆
      Finset.univ.filter (fun x : ZMod (k ^ 2) => x ^ 2 = -1) := by
    intro x hx
    rw [List.mem_toFinset, List.mem_append] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact r_sq (hseg a ha)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      rw [neg_sq]; exact r_sq (hseg a ha)
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_append, List.length_map, List.length_map,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hc
  have hR := countR (k ^ 2) hN
  rw [Nat.primeFactors_pow k (by norm_num)] at hR
  by_contra hlt
  push Not at hlt
  have : 2 ^ k.primeFactors.card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end A386671Aux

open OMA.S_oeis_a386671 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386671.main :=
  ⟨A386671Aux.part1, fun _ _ h => A386671Aux.walk_len h⟩
