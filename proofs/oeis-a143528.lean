import OMAStatements.S_oeis_a143528

/-! Proof of the A143528 conjectures (5) and (6): the row index of q equals
r = p*b_j - q*a_j for the lower convergent a_j/b_j of the cone containing (q, p). -/

namespace OMA.P143528
open OMA.S_oeis_a143528

/-- (Ud, Un, Ld, Ln): U_k = (Ud k, Un k), L_k = (Ld k, Ln k) as (denominator, numerator). -/
def V : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (0, 1, 1, 1)
  | k + 1 => ((V k).1 + 2 * (V k).2.2.1, (V k).2.1 + 2 * (V k).2.2.2,
      2 * (V k).1 + 5 * (V k).2.2.1, 2 * (V k).2.1 + 5 * (V k).2.2.2)

def Ud (k : ℕ) : ℤ := (V k).1
def Un (k : ℕ) : ℤ := (V k).2.1
def Ld (k : ℕ) : ℤ := (V k).2.2.1
def Ln (k : ℕ) : ℤ := (V k).2.2.2

lemma Ud0 : Ud 0 = 0 := rfl
lemma Un0 : Un 0 = 1 := rfl
lemma Ld0 : Ld 0 = 1 := rfl
lemma Ln0 : Ln 0 = 1 := rfl
lemma UdS (k : ℕ) : Ud (k + 1) = Ud k + 2 * Ld k := rfl
lemma UnS (k : ℕ) : Un (k + 1) = Un k + 2 * Ln k := rfl
lemma LdS (k : ℕ) : Ld (k + 1) = 2 * Ud k + 5 * Ld k := rfl
lemma LnS (k : ℕ) : Ln (k + 1) = 2 * Un k + 5 * Ln k := rfl

lemma det_UL (k : ℕ) : Un k * Ld k - Ud k * Ln k = 1 := by
  induction k with
  | zero => simp [Ud0, Un0, Ld0, Ln0]
  | succ k ih => rw [UdS, UnS, LdS, LnS]; linear_combination ih

lemma pos_aux (k : ℕ) : 0 ≤ Ud k ∧ 1 ≤ Ld k ∧ (k : ℤ) ≤ Ud k := by
  induction k with
  | zero => simp [Ud0, Un0, Ld0, Ln0]
  | succ k ih =>
    rw [UdS, LdS]; push_cast; constructor <;> [skip; constructor] <;> linarith [ih.1, ih.2.1, ih.2.2]

lemma Ud_nonneg (k : ℕ) : 0 ≤ Ud k := (pos_aux k).1
lemma Ld_pos (k : ℕ) : 1 ≤ Ld k := (pos_aux k).2.1
lemma Ud_ge (k : ℕ) : (k : ℤ) ≤ Ud k := (pos_aux k).2.2

noncomputable def lamU (k : ℕ) : ℝ := (Un k : ℝ) - (Ud k : ℝ) * Real.sqrt 2

lemma s2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma s2lo : 1.4 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma s2hi : Real.sqrt 2 < 1.5 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma lam_aux (k : ℕ) : ((Ln k : ℝ) - (Ld k : ℝ) * Real.sqrt 2 = (1 - Real.sqrt 2) * lamU k) ∧
    0 < lamU k ∧ lamU k ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp [lamU, Ud0, Un0, Ld0, Ln0]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hU : lamU (k + 1) = (3 - 2 * Real.sqrt 2) * lamU k := by
      simp only [lamU, UdS, UnS] at *; push_cast; linear_combination 2 * h1
    refine ⟨?_, ?_, ?_⟩
    · rw [hU]; simp only [lamU, LdS, LnS] at *; push_cast
      linear_combination 5 * h1 + (-2 * ((Un k : ℝ) - (Ud k : ℝ) * Real.sqrt 2)) * s2sq
    · rw [hU]; exact mul_pos (by linarith [s2hi]) h2
    · rw [hU, pow_succ]
      have : 3 - 2 * Real.sqrt 2 ≤ 1 / 2 := by linarith [s2lo]
      calc (3 - 2 * Real.sqrt 2) * lamU k ≤ (1/2) * (1/2 : ℝ) ^ k := by
            apply mul_le_mul this h3 h2.le (by norm_num)
        _ = _ := by ring


lemma conv_aux (k : ℕ) : Ld k = cK (2 * k) ∧ Ln k = cH (2 * k) ∧
    Ud (k + 1) = cK (2 * k + 1) ∧ Un (k + 1) = cH (2 * k + 1) := by
  induction k with
  | zero => simp [UdS, UnS, cK, cH, Ud0, Un0, Ld0, Ln0]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    have e2 : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
    have hL : Ld (k + 1) = cK (2 * (k + 1)) := by
      rw [e1, cK, ← h1, ← h3, LdS, UdS]; ring
    have hN : Ln (k + 1) = cH (2 * (k + 1)) := by
      rw [e1, cH, ← h2, ← h4, LnS, UnS]; ring
    refine ⟨hL, hN, ?_, ?_⟩
    · rw [e2, cK, ← e1, ← hL, ← h3, UdS (k + 1)]; ring
    · rw [e2, cH, ← e1, ← hN, ← h4, UnS (k + 1)]; ring

/-- admissible lattice point: the best upper approximate with denominator q. -/
def Adm (q p : ℤ) : Prop := 0 < q ∧ 0 < (p : ℝ) - q * Real.sqrt 2 ∧ (p : ℝ) - q * Real.sqrt 2 ≤ 1

lemma adm_num (q : ℕ) (hq : 0 < q) : Adm q (num q) := by
  refine ⟨by exact_mod_cast hq, ?_, ?_⟩ <;> simp only [num] <;> push_cast
  · linarith [Int.lt_floor_add_one ((q : ℝ) * Real.sqrt 2)]
  · linarith [Int.floor_le ((q : ℝ) * Real.sqrt 2)]

lemma num_eq_of_adm {q : ℕ} {p : ℤ} (h : Adm q p) : num q = p := by
  obtain ⟨_, h1, h2⟩ := h
  simp only [Int.cast_natCast] at h1 h2
  simp only [num]
  have : ⌊(q : ℝ) * Real.sqrt 2⌋ = p - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  omega

def r (k : ℕ) (q p : ℤ) : ℤ := p * Ld k - q * Ln k
def s (k : ℕ) (q p : ℤ) : ℤ := Un k * q - Ud k * p

lemma s_succ (k : ℕ) (q p : ℤ) : s (k + 1) q p = s k q p - 2 * r k q p := by
  simp only [s, r, UdS, UnS]; ring
lemma r_succ (k : ℕ) (q p : ℤ) : r (k + 1) q p = 5 * r k q p - 2 * s k q p := by
  simp only [s, r, LdS, LnS]; ring
lemma dec_q (k : ℕ) (q p : ℤ) : q = r k q p * Ud k + s k q p * Ld k := by
  simp only [s, r]; linear_combination (-q) * det_UL k
lemma dec_p (k : ℕ) (q p : ℤ) : p = r k q p * Un k + s k q p * Ln k := by
  simp only [s, r]; linear_combination (-p) * det_UL k

lemma lam_dec (k : ℕ) (q p : ℤ) : (p : ℝ) - q * Real.sqrt 2 =
    lamU k * ((r k q p : ℝ) - (s k q p : ℝ) * (Real.sqrt 2 - 1)) := by
  have hq := dec_q k q p
  have hp := dec_p k q p
  have h1 := (lam_aux k).1
  have hq' : (q : ℝ) = (r k q p : ℝ) * Ud k + (s k q p : ℝ) * Ld k := by exact_mod_cast hq
  have hp' : (p : ℝ) = (r k q p : ℝ) * Un k + (s k q p : ℝ) * Ln k := by exact_mod_cast hp
  rw [hq', hp']; simp only [lamU] at h1 ⊢
  linear_combination (s k q p : ℝ) * h1

lemma r_pos {q p : ℤ} (h : Adm q p) (k : ℕ) : 0 < r k q p := by
  obtain ⟨hq, h1, _⟩ := h
  have hl := lam_aux k
  have hL : (1 : ℝ) ≤ Ld k := by exact_mod_cast Ld_pos k
  have e : (r k q p : ℝ) = ((p : ℝ) - q * Real.sqrt 2) * Ld k +
      (q : ℝ) * ((Real.sqrt 2 - 1) * lamU k) := by
    simp only [r]; push_cast
    linear_combination (-(q : ℝ)) * hl.1
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have : (0 : ℝ) < r k q p := by
    rw [e]
    have : 0 < (Real.sqrt 2 - 1) * lamU k := mul_pos (by linarith [s2lo]) hl.2.1
    positivity
  exact_mod_cast this

def Lev (q p n : ℤ) : Prop := ∃ j, r j q p = n ∧ 0 ≤ s j q p ∧ s j q p ≤ 2 * r j q p

lemma lev_le {q p n : ℤ} (hA : Adm q p) (h : Lev q p n) (k : ℕ) : n ≤ r k q p := by
  obtain ⟨j, h1, h2, h3⟩ := h
  have hn : 0 < n := h1 ▸ r_pos hA j
  rcases le_total j k with hjk | hkj
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
    have : ∀ m, n ≤ r (j + m) q p ∧ s (j + m) q p ≤ 2 * r (j + m) q p := by
      intro m
      induction m with
      | zero => simp only [add_zero]; omega
      | succ m ih =>
        rw [← add_assoc, r_succ, s_succ]; constructor <;> omega
    exact (this m).1
  · have : ∀ m, m ≤ j → n ≤ r (j - m) q p ∧ 0 ≤ s (j - m) q p := by
      intro m
      induction m with
      | zero => intro _; simp only [Nat.sub_zero]; omega
      | succ m ih =>
        intro hm
        obtain ⟨a, b⟩ := ih (by omega)
        have e : j - m = (j - (m + 1)) + 1 := by omega
        rw [e, r_succ] at a
        rw [e, s_succ] at b
        have := r_pos hA (j - (m + 1))
        constructor <;> omega
    have e : k = j - (j - k) := by omega
    rw [e]; exact (this (j - k) (by omega)).1

lemma lev_unique {q p n m : ℤ} (hA : Adm q p) (h1 : Lev q p n) (h2 : Lev q p m) : n = m := by
  have a := h2
  have b := h1
  obtain ⟨i, hi, -⟩ := a
  obtain ⟨j, hj, -⟩ := b
  have x := lev_le hA h1 i
  have y := lev_le hA h2 j
  omega


lemma lev_exists {q p : ℤ} (hA : Adm q p) : ∃ j, 0 ≤ s j q p ∧ s j q p < 2 * r j q p := by
  have hq := hA.1
  have s0 : s 0 q p = q := by simp [s, Ud0, Un0, Ld0, Ln0]
  have bound : ∀ k : ℕ, s k q p ≤ q - 2 * k := by
    intro k
    induction k with
    | zero => simp [s0]
    | succ k ih => rw [s_succ]; have := r_pos hA k; push_cast; omega
  have ex : ∃ k : ℕ, s (k + 1) q p < 0 := ⟨q.toNat, by have := bound (q.toNat + 1); push_cast at this; omega⟩
  classical
  refine ⟨Nat.find ex, ?_, ?_⟩
  · rcases h : Nat.find ex with _ | i
    · rw [s0]; omega
    · have := Nat.find_min ex (show i < Nat.find ex by omega)
      omega
  · have := Nat.find_spec ex
    rw [s_succ] at this; omega

lemma levA {qv pv qw pw n m : ℤ} (hv : Adm qv pv) (hw : Adm qw pw) (hlv : Lev qv pv n)
    (hlw : Lev qw pw m) (hq : qw < qv) (hs : pw * qv ≤ pv * qw) : m < n := by
  obtain ⟨j, hj, -⟩ := hlv
  have h1 := lev_le hw hlw j
  have h2 := r_pos hv j
  have hL := Ld_pos j
  have hqw := hw.1
  have key : r j qw pw * qv ≤ qw * r j qv pv := by
    simp only [r]; nlinarith
  have : r j qw pw < r j qv pv := by nlinarith
  omega

lemma partB {q p n : ℤ} (hv : Adm q p) (hl : Lev q p n) (hn : 2 ≤ n) :
    ∃ q' p', Adm q' p' ∧ q' < q ∧ p' * q ≤ p * q' ∧ Lev q' p' (n - 1) := by
  obtain ⟨j, hs0, hs1⟩ := lev_exists hv
  have hr : r j q p = n := lev_unique hv ⟨j, rfl, hs0, hs1.le⟩ hl
  have hq := dec_q j q p
  have hp := dec_p j q p
  have hlam := lam_dec j q p
  have hla := lam_aux j
  have hdet := det_UL j
  have hUd := Ud_nonneg j
  have hLd := Ld_pos j
  have hv2 := hv.2
  set R := r j q p with hR
  set S := s j q p with hS
  have hRr : (2 : ℝ) ≤ R := by exact_mod_cast (hr ▸ hn)
  have hS0 : (0 : ℝ) ≤ S := by exact_mod_cast hs0
  have hS1 : (S : ℝ) < 2 * R := by exact_mod_cast hs1
  by_cases hsr : S < R
  · have hSR : (S : ℝ) ≤ R - 1 := by
      have : S ≤ R - 1 := by omega
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exfalso
      subst hj
      have : lamU 0 = 1 := by simp [lamU, Ud0, Un0, Ld0, Ln0]
      rw [this] at hlam
      nlinarith [s2lo, s2hi]
    have hUd1 : 1 ≤ Ud j := le_trans (by exact_mod_cast hj) (Ud_ge j)
    refine ⟨q - Ud j, p - Un j, ⟨?_, ?_, ?_⟩, ?_, ?_, ⟨j, ?_, ?_, ?_⟩⟩
    · rw [hq]; nlinarith
    · have e := lam_dec j (q - Ud j) (p - Un j)
      have e1 : r j (q - Ud j) (p - Un j) = R - 1 := by
        simp only [hR, r]; linear_combination -hdet
      have e2 : s j (q - Ud j) (p - Un j) = S := by simp only [hS, s]; ring
      rw [e, e1, e2]; push_cast
      apply mul_pos hla.2.1; nlinarith [s2lo, s2hi]
    · have : ((p - Un j : ℤ) : ℝ) - ((q - Ud j : ℤ) : ℝ) * Real.sqrt 2 =
          ((p : ℝ) - q * Real.sqrt 2) - lamU j := by push_cast; simp only [lamU]; ring
      rw [this]; linarith [hla.2.1, hv2.2]
    · omega
    · have : 0 ≤ Un j * q - Ud j * p := hs0
      nlinarith
    · simp only [r]; rw [← hr]; simp only [hR, r]; linear_combination -hdet
    · simp only [s]; have : s j q p = S := rfl; simp only [hS, s] at hs0 ⊢; nlinarith
    · simp only [r, s]; simp only [hS, hR, s, r] at hsr hr ⊢; nlinarith
  · push Not at hsr
    have hSR : (R : ℝ) ≤ S := by exact_mod_cast hsr
    refine ⟨q - Ud j - Ld j, p - Un j - Ln j, ⟨?_, ?_, ?_⟩, ?_, ?_, ⟨j, ?_, ?_, ?_⟩⟩
    · rw [hq]; nlinarith
    · have e := lam_dec j (q - Ud j - Ld j) (p - Un j - Ln j)
      have e1 : r j (q - Ud j - Ld j) (p - Un j - Ln j) = R - 1 := by
        simp only [hR, r]; linear_combination -hdet
      have e2 : s j (q - Ud j - Ld j) (p - Un j - Ln j) = S - 1 := by
        simp only [hS, s]; linear_combination -hdet
      rw [e, e1, e2]; push_cast
      have hS2 : (S : ℝ) ≤ 2 * R - 1 := by
        have : S ≤ 2 * R - 1 := by omega
        exact_mod_cast this
      have h21 : (0:ℝ) ≤ Real.sqrt 2 - 1 := by linarith [s2lo]
      apply mul_pos hla.2.1
      nlinarith [s2lo, s2hi, mul_le_mul_of_nonneg_right (show (S:ℝ) - 1 ≤ 2 * R - 2 by linarith) h21]
    · have : ((p - Un j - Ln j : ℤ) : ℝ) - ((q - Ud j - Ld j : ℤ) : ℝ) * Real.sqrt 2 =
          ((p : ℝ) - q * Real.sqrt 2) - lamU j - ((Ln j : ℝ) - Ld j * Real.sqrt 2) := by
        push_cast; simp only [lamU]; ring
      rw [this, hla.1]; nlinarith [hla.2.1, hv2.2, s2lo, s2hi]
    · omega
    · have : R ≤ S := hsr
      simp only [hS, hR, s, r] at this
      nlinarith
    · simp only [r]; rw [← hr]; simp only [hR, r]; linear_combination -hdet
    · have : s j (q - Ud j - Ld j) (p - Un j - Ln j) = S - 1 := by
        simp only [hS, s]; linear_combination -hdet
      rw [this]; omega
    · have e1 : r j (q - Ud j - Ld j) (p - Un j - Ln j) = R - 1 := by
        simp only [hR, r]; linear_combination -hdet
      have : s j (q - Ud j - Ld j) (p - Un j - Ln j) = S - 1 := by
        simp only [hS, s]; linear_combination -hdet
      rw [this, e1]; omega


lemma partC {q p : ℤ} {j : ℕ} (hv : Adm q p) (hs0 : 0 ≤ s j q p) (hs1 : s j q p < 2 * r j q p) :
    Adm (q + Ld j) (p + Ln j) ∧ Lev (q + Ld j) (p + Ln j) (r j q p) ∧
      ∀ qu pu, Adm qu pu → Lev qu pu (r j q p) → q < qu → q + Ld j ≤ qu := by
  have hdet := det_UL j
  have hUd := Ud_nonneg j
  have hLd := Ld_pos j
  have hla := lam_aux j
  have hR1 := r_pos hv j
  have e1 : r j (q + Ld j) (p + Ln j) = r j q p := by simp only [r]; ring
  have e2 : s j (q + Ld j) (p + Ln j) = s j q p + 1 := by simp only [s]; linear_combination hdet
  refine ⟨⟨by linarith [hv.1], ?_, ?_⟩, ⟨j, e1, by omega, by omega⟩, ?_⟩
  · rw [lam_dec j, e1, e2]
    have hS2 : (s j q p : ℝ) + 1 ≤ 2 * r j q p := by
      have : s j q p + 1 ≤ 2 * r j q p := by omega
      exact_mod_cast this
    have hR : (1 : ℝ) ≤ r j q p := by exact_mod_cast hR1
    have h21 : (0:ℝ) ≤ Real.sqrt 2 - 1 := by linarith [s2lo]
    apply mul_pos hla.2.1; push_cast
    nlinarith [s2lo, s2hi, mul_le_mul_of_nonneg_right hS2 h21]
  · have : ((p + Ln j : ℤ) : ℝ) - ((q + Ld j : ℤ) : ℝ) * Real.sqrt 2 =
        ((p : ℝ) - q * Real.sqrt 2) + ((Ln j : ℝ) - Ld j * Real.sqrt 2) := by push_cast; ring
    rw [this, hla.1]; nlinarith [hla.2.1, hv.2.2, s2lo]
  · intro qu pu hu hlu hqu
    have hsl : pu * q < p * qu := by
      by_contra hc
      push Not at hc
      have := levA hu hv hlu ⟨j, rfl, hs0, hs1.le⟩ hqu hc
      omega
    have hx := lev_le hu hlu j
    have hq := dec_q j q p
    have hp := dec_p j q p
    have hqu' := dec_q j qu pu
    have hpu' := dec_p j qu pu
    set R := r j q p
    set S := s j q p
    set x := r j qu pu
    set y := s j qu pu
    have key : pu * q - p * qu = x * S - y * R := by
      rw [hq, hp, hqu', hpu']; linear_combination (x * S - y * R) * hdet
    have hy : S < y := by nlinarith
    have : qu - q = (x - R) * Ud j + (y - S) * Ld j := by rw [hqu', hq]; ring
    nlinarith


lemma row_unfold (n q : ℕ) : q ∈ RowSet n ↔ 0 < q ∧ (∀ i (_ : i < n), q ∉ RowSet i) ∧
    ∃ p : ℤ, 0 < (p : ℝ) / q - Real.sqrt 2 ∧
      ∀ d : ℕ, 0 < d → d < q → (∀ i (_ : i < n), d ∉ RowSet i) →
        ∀ c : ℤ, 0 < (c : ℝ) / d - Real.sqrt 2 →
          (p : ℝ) / q - Real.sqrt 2 < (c : ℝ) / d - Real.sqrt 2 := by
  rw [RowSet]; rfl

lemma num_le {q : ℕ} {p : ℤ} (hq : 0 < q) (h : 0 < (p : ℝ) / q - Real.sqrt 2) : num q ≤ p := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have : (q : ℝ) * Real.sqrt 2 < p := by
    have := (lt_div_iff₀ hq').1 (show Real.sqrt 2 < (p : ℝ) / q by linarith)
    linarith
  have := Int.floor_lt.2 this
  simp only [num]; omega

lemma num_gt {q : ℕ} (hq : 0 < q) : 0 < (num q : ℝ) / q - Real.sqrt 2 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := (adm_num q hq).2.1
  simp only [Int.cast_natCast] at h
  have : Real.sqrt 2 < (num q : ℝ) / q := by rw [lt_div_iff₀ hq']; linarith
  linarith

lemma cmp_iff {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    (num q : ℝ) / q < (num d : ℝ) / d ↔ num q * d < num d * q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_lt_div_iff₀ hq' hd']
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma cond_iff (q : ℕ) (hq : 0 < q) (A : ℕ → Prop) :
    (∃ p : ℤ, 0 < (p : ℝ) / q - Real.sqrt 2 ∧
      ∀ d : ℕ, 0 < d → d < q → A d →
        ∀ c : ℤ, 0 < (c : ℝ) / d - Real.sqrt 2 →
          (p : ℝ) / q - Real.sqrt 2 < (c : ℝ) / d - Real.sqrt 2) ↔
    ∀ d : ℕ, 0 < d → d < q → A d → num q * d < num d * q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · rintro ⟨p, hp, h⟩ d hd hdq hA
    have h1 := h d hd hdq hA (num d) (num_gt hd)
    have h2 : (num q : ℝ) ≤ p := by exact_mod_cast num_le hq hp
    have h3 : (num q : ℝ) / q ≤ p / q := div_le_div_of_nonneg_right h2 hq'.le
    exact (cmp_iff hq hd).1 (by linarith)
  · intro h
    refine ⟨num q, num_gt hq, fun d hd hdq hA c hc => ?_⟩
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 := (cmp_iff hq hd).2 (h d hd hdq hA)
    have h2 : (num d : ℝ) ≤ c := by exact_mod_cast num_le hd hc
    have h3 : (num d : ℝ) / d ≤ c / d := div_le_div_of_nonneg_right h2 hd'.le
    linarith

lemma has_lev (q : ℕ) (hq : 0 < q) : ∃ L, Lev q (num q) L := by
  obtain ⟨j, h0, h1⟩ := lev_exists (adm_num q hq)
  exact ⟨_, j, rfl, h0, h1.le⟩

lemma lev_pos {q : ℕ} (hq : 0 < q) {L : ℤ} (h : Lev q (num q) L) : 1 ≤ L := by
  obtain ⟨j, hj, -⟩ := h
  have := r_pos (adm_num q hq) j
  omega

lemma row_char : ∀ n q : ℕ, q ∈ RowSet n ↔ 0 < q ∧ Lev q (num q) ((n : ℤ) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have early : ∀ q : ℕ, 0 < q → ((∀ i (_ : i < n), q ∉ RowSet i) ↔
      ∀ L, Lev q (num q) L → (n : ℤ) + 1 ≤ L) := by
    intro q hq
    constructor
    · intro h L hL
      by_contra hc
      push Not at hc
      have h1 := lev_pos hq hL
      apply h (L.toNat - 1) (by omega)
      rw [ih _ (by omega)]
      refine ⟨hq, ?_⟩
      have : ((L.toNat - 1 : ℕ) : ℤ) + 1 = L := by omega
      rw [this]; exact hL
    · intro h i hi hmem
      rw [ih i hi] at hmem
      have := h _ hmem.2
      omega
  intro q
  rw [row_unfold]
  constructor
  · rintro ⟨hq, he, hc⟩
    rw [cond_iff q hq] at hc
    refine ⟨hq, ?_⟩
    obtain ⟨L, hL⟩ := has_lev q hq
    have h1 := (early q hq).1 he L hL
    rcases eq_or_lt_of_le h1 with h2 | h2
    · rw [h2]; exact hL
    exfalso
    obtain ⟨q', p', hA, hlt, hsl, hL'⟩ := partB (adm_num q hq) hL (by omega)
    have hq'0 := hA.1
    set d := q'.toNat with hd
    have hdq : (d : ℤ) = q' := by omega
    rw [← hdq] at hA hlt hsl hL'
    have hp' := num_eq_of_adm hA
    rw [← hp'] at hA hsl hL'
    have hd0 : 0 < d := by omega
    have := hc d hd0 (by omega) (by
      rw [early d hd0]
      intro L' hL''
      have := lev_unique (adm_num d hd0) hL' hL''
      omega)
    linarith
  · rintro ⟨hq, hL⟩
    refine ⟨hq, (early q hq).2 (fun L hL' => by rw [lev_unique (adm_num q hq) hL hL']), ?_⟩
    rw [cond_iff q hq]
    intro d hd hdq hA
    rw [early d hd] at hA
    obtain ⟨L, hL'⟩ := has_lev d hd
    have h1 := hA L hL'
    by_contra hc
    push Not at hc
    have := levA (adm_num q hq) (adm_num d hd) hL hL' (by exact_mod_cast hdq) (by linarith)
    omega


lemma row_n (n : ℕ) (hn : 1 ≤ n) (q : ℕ) : q ∈ RowSet (n - 1) ↔ 0 < q ∧ Lev q (num q) n := by
  rw [row_char]
  have : ((n - 1 : ℕ) : ℤ) + 1 = n := by omega
  rw [this]

lemma row_inf (n : ℕ) (hn : 1 ≤ n) : (Set.ofPred (· ∈ RowSet (n - 1))).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  set j := a + n + 1 with hj
  have hUd := Ud_ge j
  have hla := lam_aux j
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℤ) * Ud j := by
    have : (1 : ℤ) ≤ Ud j := le_trans (by rw [hj]; push_cast; omega) hUd
    nlinarith
  set q := ((n : ℤ) * Ud j).toNat with hqd
  have hq : (q : ℤ) = n * Ud j := by omega
  have hA : Adm q ((n : ℤ) * Un j) := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [hq]; push_cast
      have : (n : ℝ) * (Un j : ℝ) - (n : ℝ) * (Ud j : ℝ) * Real.sqrt 2 = n * lamU j := by
        simp only [lamU]; ring
      rw [this]; apply mul_pos (by exact_mod_cast hn) hla.2.1
    · rw [hq]; push_cast
      have : (n : ℝ) * (Un j : ℝ) - (n : ℝ) * (Ud j : ℝ) * Real.sqrt 2 = n * lamU j := by
        simp only [lamU]; ring
      rw [this]
      have h2 : (n : ℝ) ≤ 2 ^ j := by
        have : n ≤ 2 ^ j := le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      have h3 : (n : ℝ) * (1 / 2) ^ j ≤ 1 := by
        rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]; exact h2
      calc (n : ℝ) * lamU j ≤ n * (1 / 2) ^ j := by
            apply mul_le_mul_of_nonneg_left hla.2.2 (by positivity)
        _ ≤ 1 := h3
  refine ⟨q, ?_, ?_⟩
  · show q ∈ RowSet (n - 1)
    rw [row_n n hn]
    refine ⟨by omega, ?_⟩
    rw [num_eq_of_adm hA]
    refine ⟨j, ?_, ?_, ?_⟩
    · simp only [r]; rw [hq]; linear_combination (n : ℤ) * det_UL j
    · simp only [s]; rw [hq]; ring_nf; rfl
    · have h1 : s j q ((n : ℤ) * Un j) = 0 := by simp only [s]; rw [hq]; ring
      have h2 : r j q ((n : ℤ) * Un j) = n := by
        simp only [r]; rw [hq]; linear_combination (n : ℤ) * det_UL j
      rw [h1, h2]; omega
  · have : (j : ℤ) ≤ (q : ℤ) := by rw [hq]; nlinarith
    omega

theorem final : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    (∃ i : ℕ, ((num (D n (k + 1)) - num (D n k) : ℚ) / ((D n (k + 1) : ℚ) - (D n k : ℚ))) =
        (cH (2 * i) : ℚ) / (cK (2 * i) : ℚ)) ∧
      num (D n k) * (D n (k + 1) : ℤ) - (D n k : ℤ) * num (D n (k + 1)) = n := by
  intro n k hn hk
  have hinf := row_inf n hn
  have e1 : D n k = Nat.nth (· ∈ RowSet (n - 1)) (k - 1) := rfl
  have e2 : D n (k + 1) = Nat.nth (· ∈ RowSet (n - 1)) (k - 1 + 1) := by
    show Nat.nth _ (k + 1 - 1) = _
    congr 1; omega
  rw [e1, e2]
  set q0 := Nat.nth (· ∈ RowSet (n - 1)) (k - 1) with hq0d
  set t1 := Nat.nth (· ∈ RowSet (n - 1)) (k - 1 + 1) with ht1d
  have hq0 : q0 ∈ RowSet (n - 1) := Nat.nth_mem_of_infinite hinf (k - 1)
  have ht1 : t1 ∈ RowSet (n - 1) := Nat.nth_mem_of_infinite hinf (k - 1 + 1)
  have hlt : q0 < t1 := Nat.nth_strictMono hinf (by omega)
  rw [row_n n hn] at hq0 ht1
  obtain ⟨hq0p, hL0⟩ := hq0
  obtain ⟨ht1p, hL1⟩ := ht1
  have hA0 := adm_num q0 hq0p
  obtain ⟨j, hs0, hs1⟩ := lev_exists hA0
  have hr : r j q0 (num q0) = n := lev_unique hA0 ⟨j, rfl, hs0, hs1.le⟩ hL0
  obtain ⟨hA', hL', hbet⟩ := partC hA0 hs0 hs1
  rw [hr] at hL' hbet
  have hLd := Ld_pos j
  set t := ((q0 : ℤ) + Ld j).toNat with htd
  have ht : (t : ℤ) = q0 + Ld j := by omega
  rw [← ht] at hA' hL'
  have hnt := num_eq_of_adm hA'
  have htS : t ∈ RowSet (n - 1) := by
    rw [row_n n hn]; refine ⟨by omega, ?_⟩; rw [hnt]; exact hL'
  have h1 : (q0 : ℤ) + Ld j ≤ t1 := hbet t1 (num t1) (adm_num t1 ht1p) hL1 (by exact_mod_cast hlt)
  have h2 : t1 ≤ t := by
    by_contra hc
    push Not at hc
    have := Nat.le_nth_of_lt_nth_succ hc htS
    rw [← hq0d] at this
    omega
  have htt : t1 = t := by omega
  rw [htt, hnt]
  have hc := conv_aux j
  refine ⟨⟨j, ?_⟩, ?_⟩
  · rw [← hc.1, ← hc.2.1]
    have : ((t : ℤ) : ℚ) = (q0 : ℚ) + (Ld j : ℚ) := by rw [ht]; push_cast; ring
    have ht' : (t : ℚ) = (q0 : ℚ) + (Ld j : ℚ) := by exact_mod_cast this
    rw [ht']; push_cast; ring_nf
  · rw [ht, ← hr]; simp only [r]; ring

end OMA.P143528

open OMA.S_oeis_a143528 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143528.main := OMA.P143528.final

-- The statement statements/oeis-a143528.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
