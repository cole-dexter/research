import OMAStatements.S_oeis_a391959

namespace A391959Aux
open OMA.S_oeis_a391959

instance fact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

def v (k : ℕ) : ℤ := (padicValNat 3 k : ℤ)

def b (n : ℕ) : ℤ := ∑ x ∈ Finset.range n, (4 * ((x : ℤ) + 1) - 2 * n - 1) * v (x + 1)

def S (n : ℕ) : ℤ := ∑ x ∈ Finset.range n, v (x + 1)

theorem sum_Icc_range (f : ℕ → ℤ) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 j, f i = ∑ x ∈ Finset.range j, f (x + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem padicValRat_prod (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ k ∈ s, f k ≠ 0) :
    padicValRat 3 (∏ k ∈ s, f k) = ∑ k ∈ s, padicValRat 3 (f k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have h1 : f x ≠ 0 := hf x (Finset.mem_insert_self x s)
    have h2 : ∏ k ∈ s, f k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk => hf k (Finset.mem_insert_of_mem hk)
    rw [padicValRat.mul h1 h2, ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

theorem a_eq (n : ℕ) : a n = b n := by
  unfold a A391956
  rw [padicValRat_prod]
  · rw [sum_Icc_range]
    unfold b
    apply Finset.sum_congr rfl
    intro x _
    rw [padicValRat.zpow, padicValRat.of_nat]
    unfold v
    push_cast
    ring
  · intro k hk
    have : (k : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      exact_mod_cast (by omega : k ≠ 0)
    exact zpow_ne_zero _ this

theorem vshift {e A i : ℕ} (hA : 3 ^ e ∣ A) (hi0 : 0 < i) (hi : i < 3 ^ e) :
    v (A + i) = v i := by
  obtain ⟨w, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : i ≠ 0) 3 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hw : w < e := by
    have h1 : 3 ^ w ≤ 3 ^ w * u := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu0)
    have h2 : 3 ^ w < 3 ^ e := lt_of_le_of_lt h1 hi
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
  obtain ⟨c, rfl⟩ := hA
  have hsplit : 3 ^ e * c + 3 ^ w * u = 3 ^ w * (3 ^ (e - w) * c + u) := by
    rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hw.le]
  have hnd : ¬ 3 ∣ 3 ^ (e - w) * c + u := by
    intro h
    apply hu
    have : 3 ∣ 3 ^ (e - w) * c := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) c
    exact (Nat.dvd_add_right this).mp h
  unfold v
  rw [hsplit, padicValNat.mul (by positivity) (by intro h; apply hnd; rw [h]; exact dvd_zero 3),
    padicValNat.mul (by positivity) hu0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd, padicValNat.eq_zero_of_not_dvd hu]

theorem block {A B : ℕ} (h : ∀ i, 0 < i → i ≤ B → v (A + i) = v i) :
    b (A + B) = b A + b B + 2 * A * S B - 2 * B * S A ∧ S (A + B) = S A + S B := by
  have hv : ∀ x ∈ Finset.range B, v (A + x + 1) = v (x + 1) := by
    intro x hx
    have := Finset.mem_range.mp hx
    rw [add_assoc]; exact h (x + 1) (by omega) (by omega)
  constructor
  · unfold b S
    rw [Finset.sum_range_add]
    have e1 : ∑ x ∈ Finset.range A, (4 * ((x : ℤ) + 1) - 2 * ((A + B : ℕ) : ℤ) - 1) * v (x + 1) =
        ∑ x ∈ Finset.range A, (4 * ((x : ℤ) + 1) - 2 * (A : ℤ) - 1) * v (x + 1) -
          2 * B * ∑ x ∈ Finset.range A, v (x + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _; push_cast; ring
    have e2 : ∑ x ∈ Finset.range B,
        (4 * (((A + x : ℕ) : ℤ) + 1) - 2 * ((A + B : ℕ) : ℤ) - 1) * v (A + x + 1) =
        ∑ x ∈ Finset.range B, (4 * ((x : ℤ) + 1) - 2 * (B : ℤ) - 1) * v (x + 1) +
          2 * A * ∑ x ∈ Finset.range B, v (x + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x hx; rw [hv x hx]; push_cast; ring
    rw [e1, e2]; ring
  · unfold S
    rw [Finset.sum_range_add, Finset.sum_congr rfl hv]

theorem S_succ (n : ℕ) : S (n + 1) = S n + v (n + 1) := by
  unfold S; rw [Finset.sum_range_succ]

theorem v_mul_pow (t e : ℕ) (ht : 0 < t) : v (t * 3 ^ e) = v t + e := by
  unfold v
  rw [padicValNat.mul (by omega) (by positivity), padicValNat.prime_pow]
  push_cast; ring

theorem v_small (t : ℕ) (h0 : 0 < t) (h5 : t < 3) : v t = 0 := by
  unfold v
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

theorem v_pow (e : ℕ) : v (3 ^ e) = e := by
  have := v_mul_pow 1 e (by norm_num)
  rw [one_mul] at this
  rw [this]; unfold v; simp

/-- multiples `t * 3^e` with `t ≤ 2`. -/
theorem small_mul (e : ℕ) : ∀ t : ℕ, t ≤ 2 →
    b (t * 3 ^ e) = t * b (3 ^ e) ∧ S (t * 3 ^ e) = t * S (3 ^ e) := by
  intro t
  induction t with
  | zero => intro _; simp [b, S]
  | succ t ih =>
    intro ht
    obtain ⟨ihb, ihS⟩ := ih (by omega)
    have hcond : ∀ i, 0 < i → i ≤ 3 ^ e → v (t * 3 ^ e + i) = v i := by
      intro i hi0 hi
      rcases Nat.lt_or_ge i (3 ^ e) with hlt | hge
      · exact vshift (Dvd.intro_left t rfl) hi0 hlt
      · have : i = 3 ^ e := le_antisymm hi hge
        subst this
        rw [show t * 3 ^ e + 3 ^ e = (t + 1) * 3 ^ e by ring, v_mul_pow _ _ (by omega),
          v_small (t + 1) (by omega) (by omega), v_pow]
        ring
    obtain ⟨hb, hS⟩ := block hcond
    rw [show (t + 1) * 3 ^ e = t * 3 ^ e + 3 ^ e by ring, hb, hS, ihb, ihS]
    push_cast
    constructor <;> ring

theorem S_jpow (m : ℕ) : ∀ j : ℕ, S (j * 3 ^ m) = j * S (3 ^ m) + S j := by
  intro j
  induction j with
  | zero => simp [S]
  | succ j ih =>
    have hB : ∀ i, 0 < i → i ≤ 3 ^ m - 1 → v (j * 3 ^ m + i) = v i := by
      intro i hi0 hi
      exact vshift (Dvd.intro_left j rfl) hi0 (by have := Nat.one_le_pow m 3 (by norm_num); omega)
    obtain ⟨_, hS⟩ := block hB
    have hp : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    have e1 : (j + 1) * 3 ^ m = (j * 3 ^ m + (3 ^ m - 1)) + 1 := by
      rw [add_mul, one_mul]; omega
    have e2 : S (3 ^ m) = S (3 ^ m - 1) + m := by
      conv_lhs => rw [show 3 ^ m = (3 ^ m - 1) + 1 by omega]
      rw [S_succ, show 3 ^ m - 1 + 1 = 3 ^ m by omega, v_pow]
    rw [e1, S_succ, hS, ih, show j * 3 ^ m + (3 ^ m - 1) + 1 = (j + 1) * 3 ^ m by
      rw [add_mul, one_mul]; omega, v_mul_pow _ _ (by omega), S_succ (j), e2]
    push_cast; ring

theorem S_three : S 3 = 1 := by
  have h : v 3 = 1 := by
    have := v_pow 1; simpa using this
  simp [S, Finset.sum_range_succ, h, v_small]

theorem A051064_eq (i : ℕ) (hi : 0 < i) : (A051064 i : ℤ) = 1 + v i := by
  unfold A051064 v
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
  push_cast; ring

theorem step (n : ℕ) : b (n + 1) = b n + (2 * n + 1) * v (n + 1) - 2 * S n := by
  unfold b S
  rw [Finset.sum_range_succ]
  have e1 : ∑ x ∈ Finset.range n, (4 * ((x : ℤ) + 1) - 2 * ((n + 1 : ℕ) : ℤ) - 1) * v (x + 1) =
      ∑ x ∈ Finset.range n, (4 * ((x : ℤ) + 1) - 2 * (n : ℤ) - 1) * v (x + 1) -
        2 * ∑ x ∈ Finset.range n, v (x + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _; push_cast; ring
  rw [e1]; push_cast; ring

theorem eq1 (e : ℕ) : b (3 ^ (e + 1)) = 3 * b (3 ^ e) + 2 * 3 ^ (e + 1) - 1 := by
  obtain ⟨Q, hQ⟩ : ∃ Q, 3 ^ e = Q + 1 := ⟨3 ^ e - 1, by have := Nat.one_le_pow e 3 (by norm_num); omega⟩
  have hP : 3 ^ (e + 1) = (2 * (Q + 1) + Q) + 1 := by rw [pow_succ]; omega
  have hz : (3 : ℤ) ^ (e + 1) = 3 * (Q : ℤ) + 3 := by
    have h1 : ((3 ^ e : ℕ) : ℤ) = (Q : ℤ) + 1 := by exact_mod_cast hQ
    push_cast at h1
    rw [pow_succ, h1]; ring
  obtain ⟨hb2, hS2⟩ := small_mul e 2 (by norm_num)
  rw [hQ] at hb2 hS2
  have hB : ∀ i, 0 < i → i ≤ Q → v (2 * (Q + 1) + i) = v i := by
    intro i hi0 hi
    exact vshift (e := e) (by rw [← hQ]; exact Dvd.intro_left 2 rfl) hi0 (by omega)
  obtain ⟨hbb, hSb⟩ := block hB
  have hvQ : v (Q + 1) = e := by rw [← hQ, v_pow]
  have hvP : v (2 * (Q + 1) + Q + 1) = (e : ℤ) + 1 := by rw [← hP, v_pow]; push_cast; ring
  have hb1 := step Q
  have hs1 := S_succ Q
  rw [hP, hQ, hz, step, hbb, hSb, hb2, hS2, hvP, hb1, hs1, hvQ]
  push_cast
  ring

end A391959Aux

open OMA.S_oeis_a391959 A391959Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a391959.main := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a_eq]; simp [b, v]
  · intro n hn
    obtain ⟨e, rfl⟩ : ∃ e, n = e + 1 := ⟨n - 1, by omega⟩
    rw [a_eq, a_eq, Nat.add_sub_cancel, eq1]
  · intro n m k hm hk0 hk3
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hcond : ∀ i, 0 < i → i ≤ 3 ^ m' * k → v (n * 3 ^ (m' + 1) + i) = v i := by
      intro i hi0 hi
      apply vshift (Dvd.intro_left n rfl) hi0
      have : 3 ^ m' * k < 3 ^ (m' + 1) := by
        rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left hk3 (by positivity)
      omega
    obtain ⟨hb, _⟩ := block hcond
    obtain ⟨hbk, hSk⟩ := small_mul m' k (by omega)
    have hSA := S_jpow (m' + 1) n
    have h3 := S_jpow m' 3
    rw [S_three, show 3 * 3 ^ m' = 3 ^ (m' + 1) by ring] at h3
    have hsum : ∑ i ∈ Finset.Icc 1 n, (A051064 i : ℤ) = n + S n := by
      rw [sum_Icc_range]
      unfold S
      rw [Finset.sum_congr rfl (fun x _ => A051064_eq (x + 1) (by omega)), Finset.sum_add_distrib]
      simp
    rw [a_eq, a_eq, a_eq, hsum, hb, mul_comm (3 ^ m') k, hbk, hSk, hSA, h3]
    rw [mul_comm k (3 ^ m')]
    push_cast
    ring

-- The statement statements/oeis-a391959.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
