import OMAStatements.S_oeis_a364367

/-!
# A364367: ballot-admissible (3,n) Fibonaccian strings are counted by A004148

Proof outline.
* Reading S from its last entry, write y(t) = S(n-t) - 3(n-t-1) - 1 in {0,1,2} (t = 0..n-1).
  The two ballot sums (r = 1, 2) over the last q entries are the coordinates after q steps of a
  walk in the quarter plane whose steps alternate between the weights of the standard
  representation V of sl(3) and of its dual (the letter at an even position moves by (1,0),
  (-1,1), (0,-1), at an odd position by (0,1), (1,-1), (-1,0)); S has no consecutive integers
  iff the word y has no factor 0 2. `N n A B e f` counts such words from the point (A, B).
* Restricting the sl(3)-representation of highest weight (A, B) to the sl(2) of a Levi
  subalgebra, the weight h appears with multiplicity `mz A B h` = the number of i in [0, A]
  with h - i in [0, B]. The Pieri rule V (x) V(A,B) = sum V(A,B)+step turns into the identity
  `pw_even` / `pw_odd` between these multiplicities and those of (1 + C^2) (x) Res V(A,B).
* Hence the walk count from (A, B) equals the sum over h of `mz A B h` times the number
  `PN n h false` of peakless Motzkin paths from height h to 0 (`core`): both sides satisfy the
  same two-step recursion (the forbidden factor 0 2 of the walk and the forbidden peak U D of the
  path are both a step followed by its inverse). At (A, B) = (0, 0) this is the conjecture.
-/

open Finset

namespace OMA.A364367Aux

/-- getter for words, 0 outside -/
def ext {n : ℕ} (y : Fin n → Fin 3) (t : ℕ) : Fin 3 := if h : t < n then y ⟨t, h⟩ else 0

/-- prepend a letter to a getter -/
def consG (a : Fin 3) (g : ℕ → Fin 3) : ℕ → Fin 3
  | 0 => a
  | t + 1 => g t

lemma ext_cons {n : ℕ} (a : Fin 3) (y : Fin n → Fin 3) :
    ext (Fin.cons a y : Fin (n + 1) → Fin 3) = consG a (ext y) := by
  funext t
  rcases t with _ | t
  · simp [ext, consG]
  · show ext (Fin.cons a y : Fin (n + 1) → Fin 3) (t + 1) = ext y t
    unfold ext
    by_cases h : t < n
    · rw [dif_pos (by omega), dif_pos h]
      have : (⟨t + 1, by omega⟩ : Fin (n + 1)) = Fin.succ ⟨t, h⟩ := rfl
      rw [this, Fin.cons_succ]
    · rw [dif_neg (by omega), dif_neg h]

open Classical in
lemma sum_cons {n : ℕ} (P : (ℕ → Fin 3) → Prop) :
    (∑ y : Fin (n + 1) → Fin 3, if P (ext y) then (1 : ℤ) else 0) =
      ∑ a : Fin 3, ∑ y : Fin n → Fin 3, if P (consG a (ext y)) then (1 : ℤ) else 0 := by
  rw [← (Fin.consEquiv (fun _ => Fin 3)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [show ((Fin.consEquiv (fun _ => Fin 3)) (a, y) : Fin (n + 1) → Fin 3) = Fin.cons a y from rfl,
    ext_cons]

open Classical in
lemma sum_zero (P : (ℕ → Fin 3) → Prop) :
    (∑ y : Fin 0 → Fin 3, if P (ext y) then (1 : ℤ) else 0) = if P (fun _ => 0) then 1 else 0 := by
  rw [Fintype.sum_unique]
  congr 2

lemma ite_iff {P P' : Prop} [Decidable P] [Decidable P'] (h : P ↔ P') (x y : ℤ) :
    (if P then x else y) = (if P' then x else y) := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun h' => hp (h.2 h'))]

/-! ## The two-dimensional walk -/

/-- contribution of a letter to the first ballot counter (r = 1) at position t from the end -/
def ca (t : ℕ) (a : Fin 3) : ℤ :=
  if t % 2 = 0 then (if a = 0 then 1 else if a = 1 then -1 else 0)
  else (if a = 1 then 1 else if a = 2 then -1 else 0)

/-- contribution to the second ballot counter (r = 2) -/
def cb (t : ℕ) (a : Fin 3) : ℤ :=
  if t % 2 = 0 then (if a = 1 then 1 else if a = 2 then -1 else 0)
  else (if a = 0 then 1 else if a = 1 then -1 else 0)

lemma ca_e (t : ℕ) (h : t % 2 = 0) (a : Fin 3) :
    ca t a = if a = 0 then 1 else if a = 1 then -1 else 0 := by unfold ca; rw [if_pos h]
lemma ca_o (t : ℕ) (h : t % 2 = 1) (a : Fin 3) :
    ca t a = if a = 1 then 1 else if a = 2 then -1 else 0 := by unfold ca; rw [if_neg (by omega)]
lemma cb_e (t : ℕ) (h : t % 2 = 0) (a : Fin 3) :
    cb t a = if a = 1 then 1 else if a = 2 then -1 else 0 := by unfold cb; rw [if_pos h]
lemma cb_o (t : ℕ) (h : t % 2 = 1) (a : Fin 3) :
    cb t a = if a = 0 then 1 else if a = 1 then -1 else 0 := by unfold cb; rw [if_neg (by omega)]

def Q (n : ℕ) (A B : ℤ) (e : ℕ) (f : Bool) (g : ℕ → Fin 3) : Prop :=
  (∀ i ≤ n, 0 ≤ A + ∑ t ∈ range i, ca (e + t) (g t) ∧ 0 ≤ B + ∑ t ∈ range i, cb (e + t) (g t)) ∧
    (∀ t, t + 1 < n → ¬ (g t = 0 ∧ g (t + 1) = 2)) ∧
    (f = true → 0 < n → g 0 ≠ 2)

lemma Q_zero (A B : ℤ) (e : ℕ) (f : Bool) (g : ℕ → Fin 3) : Q 0 A B e f g ↔ 0 ≤ A ∧ 0 ≤ B := by
  unfold Q
  constructor
  · rintro ⟨h1, -, -⟩
    simpa using h1 0 le_rfl
  · rintro ⟨hA, hB⟩
    refine ⟨fun i hi => ?_, fun t ht => by omega, fun _ h => by omega⟩
    obtain rfl : i = 0 := by omega
    simpa using ⟨hA, hB⟩

lemma Q_succ (n : ℕ) (A B : ℤ) (e : ℕ) (f : Bool) (a : Fin 3) (g : ℕ → Fin 3) :
    Q (n + 1) A B e f (consG a g) ↔
      (0 ≤ A ∧ 0 ≤ B ∧ ¬ (f = true ∧ a = 2)) ∧
        Q n (A + ca e a) (B + cb e a) (e + 1) (decide (a = 0)) g := by
  have hs : ∀ (c : ℕ → Fin 3 → ℤ) (i : ℕ), ∑ t ∈ range (i + 1), c (e + t) (consG a g t) =
      c e a + ∑ t ∈ range i, c (e + 1 + t) (g t) := by
    intro c i
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [show e + (t + 1) = e + 1 + t by omega]
    rfl
  unfold Q
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h0 := h1 0 (by omega)
    simp only [Finset.range_zero, Finset.sum_empty, add_zero] at h0
    refine ⟨⟨h0.1, h0.2, fun ⟨hf, ha⟩ => h3 hf (by omega) ha⟩, fun i hi => ?_, fun t ht => ?_,
      fun hf hn => ?_⟩
    · have := h1 (i + 1) (by omega)
      rw [hs ca, hs cb] at this
      constructor <;> linarith [this.1, this.2]
    · exact h2 (t + 1) (by omega)
    · intro hg
      exact h2 0 (by omega) ⟨by simpa [consG] using hf, hg⟩
  · rintro ⟨⟨hA, hB, hf⟩, h1, h2, h3⟩
    refine ⟨fun i hi => ?_, fun t ht => ?_, fun hf' _ ha => hf ⟨hf', ha⟩⟩
    · rcases i with _ | i
      · simpa using ⟨hA, hB⟩
      · rw [hs ca, hs cb]
        have := h1 i (by omega)
        constructor <;> linarith [this.1, this.2]
    · rcases t with _ | t
      · rintro ⟨ha, hg⟩
        exact h3 (by simpa [consG] using ha) (by omega) hg
      · exact h2 t (by omega)

open Classical in
noncomputable def N (n : ℕ) (A B : ℤ) (e : ℕ) (f : Bool) : ℤ :=
  ∑ y : Fin n → Fin 3, if Q n A B e f (ext y) then 1 else 0

open Classical in
lemma N_zero (A B : ℤ) (e : ℕ) (f : Bool) : N 0 A B e f = if 0 ≤ A ∧ 0 ≤ B then 1 else 0 := by
  unfold N
  rw [sum_zero]
  by_cases h : 0 ≤ A ∧ 0 ≤ B
  · rw [if_pos ((Q_zero _ _ _ _ _).2 h), if_pos h]
  · rw [if_neg (fun hq => h ((Q_zero _ _ _ _ _).1 hq)), if_neg h]

open Classical in
lemma N_succ (n : ℕ) (A B : ℤ) (e : ℕ) (f : Bool) :
    N (n + 1) A B e f = if 0 ≤ A ∧ 0 ≤ B then
      ∑ a : Fin 3, (if f = true ∧ a = 2 then 0 else N n (A + ca e a) (B + cb e a) (e + 1) (decide (a = 0)))
      else 0 := by
  unfold N
  rw [sum_cons]
  simp only [Q_succ]
  split_ifs with hAB
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs with hfa
    · exact Finset.sum_eq_zero (fun y _ => by rw [if_neg (by tauto)])
    · exact Finset.sum_congr rfl (fun y _ => by
        by_cases hq : Q n (A + ca e a) (B + cb e a) (e + 1) (decide (a = 0)) (ext y)
        · rw [if_pos ⟨⟨hAB.1, hAB.2, hfa⟩, hq⟩, if_pos hq]
        · rw [if_neg (by tauto), if_neg hq])
  · exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun y _ => by rw [if_neg (by tauto)]))

lemma N_neg (n : ℕ) (A B : ℤ) (e : ℕ) (f : Bool) (h : ¬ (0 ≤ A ∧ 0 ≤ B)) : N n A B e f = 0 := by
  rcases n with _ | n
  · rw [N_zero, if_neg h]
  · rw [N_succ, if_neg h]

open Classical in
lemma N_parity (n : ℕ) (A B : ℤ) (e : ℕ) (f : Bool) : N n A B (e + 2) f = N n A B e f := by
  have hca : ∀ t a, ca (e + 2 + t) a = ca (e + t) a := by
    intro t a; unfold ca; rw [show (e + 2 + t) % 2 = (e + t) % 2 by omega]
  have hcb : ∀ t a, cb (e + 2 + t) a = cb (e + t) a := by
    intro t a; unfold cb; rw [show (e + 2 + t) % 2 = (e + t) % 2 by omega]
  unfold N
  refine Finset.sum_congr rfl (fun y _ => ite_iff ?_ _ _)
  unfold Q
  simp only [hca, hcb]

lemma N_flag_zero (A B : ℤ) (e : ℕ) (f : Bool) : N 0 A B e f = N 0 A B e false := by
  rw [N_zero, N_zero]

/-- the two-step recursion of the walk count -/
lemma N_rec2 (n : ℕ) (A B : ℤ) (e : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    N (n + 1) A B e false + (if n = 0 then 0 else N (n - 1) A B e false) =
      ∑ a : Fin 3, N n (A + ca e a) (B + cb e a) (e + 1) false := by
  have f1 : ¬ (false = true ∧ (0 : Fin 3) = 2) := by decide
  have f2 : ¬ (false = true ∧ (1 : Fin 3) = 2) := by decide
  have f3 : ¬ (false = true ∧ (2 : Fin 3) = 2) := by decide
  have t1 : ¬ (true = true ∧ (0 : Fin 3) = 2) := by decide
  have t2 : ¬ (true = true ∧ (1 : Fin 3) = 2) := by decide
  have t3 : (true = true ∧ (2 : Fin 3) = 2) := by decide
  have d0 : decide ((0 : Fin 3) = 0) = true := by decide
  have d1 : decide ((1 : Fin 3) = 0) = false := by decide
  have d2 : decide ((2 : Fin 3) = 0) = false := by decide
  rw [N_succ, if_pos ⟨hA, hB⟩, Fin.sum_univ_three, Fin.sum_univ_three, if_neg f1, if_neg f2, if_neg f3,
    d0, d1, d2]
  rcases n with _ | k
  · rw [if_pos rfl, add_zero, N_flag_zero]
  · rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    have hpos : 0 ≤ A + ca e 0 ∧ 0 ≤ B + cb e 0 := by
      unfold ca cb
      rcases Nat.mod_two_eq_zero_or_one e with he | he
      · rw [if_pos he, if_pos he]; simp; omega
      · rw [if_neg (by omega), if_neg (by omega)]; simp; omega
    have e2 : A + ca e 0 + ca (e + 1) 2 = A ∧ B + cb e 0 + cb (e + 1) 2 = B := by
      rcases Nat.mod_two_eq_zero_or_one e with he | he
      · have he' : (e + 1) % 2 = 1 := by omega
        rw [ca_e _ he, cb_e _ he, ca_o _ he', cb_o _ he']; simp
      · have he' : (e + 1) % 2 = 0 := by omega
        rw [ca_o _ he, cb_o _ he, ca_e _ he', cb_e _ he']; simp
    have key : N (k + 1) (A + ca e 0) (B + cb e 0) (e + 1) true + N k A B e false =
        N (k + 1) (A + ca e 0) (B + cb e 0) (e + 1) false := by
      rw [N_succ, N_succ, if_pos hpos, if_pos hpos, Fin.sum_univ_three, Fin.sum_univ_three,
        if_neg f1, if_neg f2, if_neg f3, if_neg t1, if_neg t2, if_pos t3, e2.1, e2.2,
        show N k A B (e + 1 + 1) (decide ((2 : Fin 3) = 0)) = N k A B e false by
          rw [d2, show e + 1 + 1 = e + 2 by omega, N_parity]]
      ring
    rw [← key]
    ring

/-! ## Peakless Motzkin paths -/

def d (a : Fin 3) : ℤ := (a.val : ℤ) - 1

def R (n : ℕ) (h : ℤ) (f : Bool) (g : ℕ → Fin 3) : Prop :=
  (∀ i ≤ n, 0 ≤ h + ∑ t ∈ range i, d (g t)) ∧ h + ∑ t ∈ range n, d (g t) = 0 ∧
    (∀ t, t + 1 < n → ¬ (g t = 2 ∧ g (t + 1) = 0)) ∧ (f = true → 0 < n → g 0 ≠ 0)

lemma R_zero (h : ℤ) (f : Bool) (g : ℕ → Fin 3) : R 0 h f g ↔ h = 0 := by
  unfold R
  constructor
  · rintro ⟨-, h2, -, -⟩
    simpa using h2
  · rintro rfl
    refine ⟨fun i hi => ?_, by simp, fun t ht => by omega, fun _ h => by omega⟩
    obtain rfl : i = 0 := by omega
    simp

lemma R_succ (n : ℕ) (h : ℤ) (f : Bool) (a : Fin 3) (g : ℕ → Fin 3) :
    R (n + 1) h f (consG a g) ↔ (0 ≤ h ∧ ¬ (f = true ∧ a = 0)) ∧ R n (h + d a) (decide (a = 2)) g := by
  have hs : ∀ i : ℕ, ∑ t ∈ range (i + 1), d (consG a g t) = d a + ∑ t ∈ range i, d (g t) := by
    intro i
    rw [Finset.sum_range_succ', add_comm]
    rfl
  unfold R
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h0 := h1 0 (by omega)
    simp only [Finset.range_zero, Finset.sum_empty, add_zero] at h0
    refine ⟨⟨h0, fun ⟨hf, ha⟩ => h4 hf (by omega) ha⟩, fun i hi => ?_, ?_, fun t ht => ?_,
      fun hf hn => ?_⟩
    · have := h1 (i + 1) (by omega)
      rw [hs] at this
      linarith
    · rw [hs] at h2
      linarith
    · exact h3 (t + 1) (by omega)
    · intro hg
      exact h3 0 (by omega) ⟨by simpa [consG] using hf, hg⟩
  · rintro ⟨⟨hh, hf⟩, h1, h2, h3, h4⟩
    refine ⟨fun i hi => ?_, ?_, fun t ht => ?_, fun hf' _ ha => hf ⟨hf', ha⟩⟩
    · rcases i with _ | i
      · simpa using hh
      · rw [hs]
        have := h1 i (by omega)
        linarith
    · rw [hs]
      linarith
    · rcases t with _ | t
      · rintro ⟨ha, hg⟩
        exact h4 (by simpa [consG] using ha) (by omega) hg
      · exact h3 t (by omega)

open Classical in
noncomputable def PN (n : ℕ) (h : ℤ) (f : Bool) : ℤ :=
  ∑ y : Fin n → Fin 3, if R n h f (ext y) then 1 else 0

open Classical in
lemma PN_zero (h : ℤ) (f : Bool) : PN 0 h f = if h = 0 then 1 else 0 := by
  unfold PN
  rw [sum_zero]
  exact ite_iff (R_zero _ _ _) _ _

open Classical in
lemma PN_succ (n : ℕ) (h : ℤ) (f : Bool) :
    PN (n + 1) h f = if 0 ≤ h then
      ∑ a : Fin 3, (if f = true ∧ a = 0 then 0 else PN n (h + d a) (decide (a = 2))) else 0 := by
  unfold PN
  rw [sum_cons]
  simp only [R_succ]
  split_ifs with hh
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs with hfa
    · exact Finset.sum_eq_zero (fun y _ => by rw [if_neg (by tauto)])
    · exact Finset.sum_congr rfl (fun y _ => by
        by_cases hq : R n (h + d a) (decide (a = 2)) (ext y)
        · rw [if_pos ⟨⟨hh, hfa⟩, hq⟩, if_pos hq]
        · rw [if_neg (by tauto), if_neg hq])
  · exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun y _ => by rw [if_neg (by tauto)]))

lemma PN_neg (n : ℕ) (h : ℤ) (f : Bool) (hh : h < 0) : PN n h f = 0 := by
  rcases n with _ | n
  · rw [PN_zero, if_neg (by omega)]
  · rw [PN_succ, if_neg (by omega)]

lemma PN_rec2 (n : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    PN (n + 1) h false + (if n = 0 then 0 else PN (n - 1) h false) =
      PN n (h - 1) false + PN n h false + PN n (h + 1) false := by
  have f1 : ¬ (false = true ∧ (0 : Fin 3) = 0) := by decide
  have f2 : ¬ (false = true ∧ (1 : Fin 3) = 0) := by decide
  have f3 : ¬ (false = true ∧ (2 : Fin 3) = 0) := by decide
  have t1 : (true = true ∧ (0 : Fin 3) = 0) := by decide
  have t2 : ¬ (true = true ∧ (1 : Fin 3) = 0) := by decide
  have t3 : ¬ (true = true ∧ (2 : Fin 3) = 0) := by decide
  have d0 : decide ((0 : Fin 3) = 2) = false := by decide
  have d1 : decide ((1 : Fin 3) = 2) = false := by decide
  have d2 : decide ((2 : Fin 3) = 2) = true := by decide
  have v0 : ∀ x : ℤ, x + d 0 = x - 1 := fun x => by simp [d]; ring
  have v1 : ∀ x : ℤ, x + d 1 = x := fun x => by simp [d]
  have v2 : ∀ x : ℤ, x + d 2 = x + 1 := fun x => by simp [d]
  rw [PN_succ, if_pos hh, Fin.sum_univ_three, if_neg f1, if_neg f2, if_neg f3, d0, d1, d2, v0, v1, v2]
  rcases n with _ | k
  · rw [if_pos rfl, add_zero, PN_zero (h + 1) true, PN_zero (h + 1) false]
  · rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    have key : PN (k + 1) (h + 1) true + PN k h false = PN (k + 1) (h + 1) false := by
      rw [PN_succ, PN_succ, if_pos (by omega), if_pos (by omega), Fin.sum_univ_three, Fin.sum_univ_three,
        if_neg f1, if_neg f2, if_neg f3, if_pos t1, if_neg t2, if_neg t3, v0, v1, v2,
        show h + 1 - 1 = h by ring, d0]
      ring
    rw [← key]
    ring

/-! ## Branching multiplicities and the key identity -/

/-- the number of i with 0 ≤ i ≤ A and 0 ≤ h - i ≤ B (the multiplicity of the SL2-weight h in the
restriction of the SL3-representation of highest weight (A, B)) -/
def mz (A B h : ℤ) : ℤ := max 0 (min A h - max 0 (h - B) + 1)

lemma mz_symm (A B h : ℤ) : mz A B h = mz B A h := by unfold mz; omega
lemma mz_m1 (A B : ℤ) : mz A B (-1) = 0 := by unfold mz; omega
lemma mz_out (A B h : ℤ) (hh : ¬ (0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ h ∧ h ≤ A + B)) : mz A B h = 0 := by unfold mz; omega
lemma s1 (A B h : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    mz (A + 1) B h = mz A B h + (if h - B ≤ A + 1 ∧ A + 1 ≤ h then 1 else 0) := by
  unfold mz; split_ifs <;> omega
lemma s2 (A B h : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    mz A (B - 1) h = mz A B h - (if 0 ≤ h - B ∧ h - B ≤ A then 1 else 0) := by
  unfold mz; split_ifs <;> omega
lemma s3 (A B h : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    mz (A - 1) (B + 1) h = mz A B h + (if 0 ≤ h - B - 1 ∧ h - B - 1 ≤ A then 1 else 0)
      - (if h - B - 1 ≤ A ∧ A ≤ h then 1 else 0) := by
  unfold mz; split_ifs <;> omega
lemma s4 (A B h : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h) :
    mz A B (h + 1) = mz A B h + (if 0 ≤ h + 1 ∧ h + 1 ≤ A then 1 else 0)
      - (if 0 ≤ h - B ∧ h - B ≤ A then 1 else 0) := by
  unfold mz; split_ifs <;> omega
lemma s5 (A B h : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h) :
    mz A B (h - 1) = mz A B h - (if 0 ≤ h ∧ h ≤ A then 1 else 0)
      + (if 0 ≤ h - 1 - B ∧ h - 1 - B ≤ A then 1 else 0) := by
  unfold mz; split_ifs <;> omega
lemma pw_even (A B h : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h) :
    mz A B (h - 1) + mz A B h + mz A B (h + 1) = mz (A + 1) B h + mz (A - 1) (B + 1) h + mz A (B - 1) h := by
  rw [s1 A B h hA hB, s2 A B h hA hB, s3 A B h hA hB, s4 A B h hA hB hh, s5 A B h hA hB hh]
  split_ifs <;> omega
lemma pw_odd (A B h : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h) :
    mz A B (h - 1) + mz A B h + mz A B (h + 1) = mz A (B + 1) h + mz (A + 1) (B - 1) h + mz (A - 1) B h := by
  rw [mz_symm A B (h - 1), mz_symm A B h, mz_symm A B (h + 1), pw_even B A h hB hA hh,
    mz_symm (B + 1) A, mz_symm (B - 1) (A + 1), mz_symm B (A - 1)]

lemma pieri (F : ℤ → ℤ) (hF : F (-1) = 0) (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (K : ℕ)
    (hK : A + B + 3 ≤ K) :
    ∑ h ∈ range K, (mz A B ((h : ℤ) - 1) + mz A B h + mz A B ((h : ℤ) + 1)) * F h =
      ∑ h ∈ range K, mz A B h * (F ((h : ℤ) - 1) + F h + F ((h : ℤ) + 1)) := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have S1 : ∑ h ∈ range (K' + 1), mz A B h * F ((h : ℤ) + 1) =
      ∑ h ∈ range (K' + 1), mz A B ((h : ℤ) - 1) * F h := by
    rw [Finset.sum_range_succ (fun h : ℕ => mz A B h * F ((h : ℤ) + 1)),
      Finset.sum_range_succ' (fun h : ℕ => mz A B ((h : ℤ) - 1) * F h)]
    rw [mz_out A B K' (by push_cast at hK ⊢; omega), zero_mul, add_zero]
    simp only [Nat.cast_zero, zero_sub, mz_m1, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    push_cast
    ring_nf
  have S3 : ∑ h ∈ range (K' + 1), mz A B h * F ((h : ℤ) - 1) =
      ∑ h ∈ range (K' + 1), mz A B ((h : ℤ) + 1) * F h := by
    rw [Finset.sum_range_succ' (fun h : ℕ => mz A B h * F ((h : ℤ) - 1)),
      Finset.sum_range_succ (fun h : ℕ => mz A B ((h : ℤ) + 1) * F h)]
    simp only [Nat.cast_zero, zero_sub, hF, mul_zero, add_zero]
    rw [mz_out A B ((K' : ℤ) + 1) (by push_cast at hK ⊢; omega), zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    push_cast
    ring_nf
  have : ∀ h : ℕ, mz A B h * (F ((h : ℤ) - 1) + F h + F ((h : ℤ) + 1)) =
      mz A B h * F ((h : ℤ) - 1) + mz A B h * F h + mz A B h * F ((h : ℤ) + 1) := fun h => by ring
  simp only [this, Finset.sum_add_distrib, S1, S3, add_mul]
  ring

noncomputable def G (n : ℕ) (A B : ℤ) : ℤ := ∑ h ∈ range (A + B + 1).toNat, mz A B h * PN n h false

lemma G_eq (n : ℕ) (A B : ℤ) (K : ℕ) (hK : A + B + 1 ≤ K) :
    G n A B = ∑ h ∈ range K, mz A B h * PN n h false := by
  unfold G
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    simp only [Finset.mem_range] at hx
    rw [mz_out A B x (by omega), zero_mul]

lemma G_neg (n : ℕ) (A B : ℤ) (h : ¬ (0 ≤ A ∧ 0 ≤ B)) : G n A B = 0 := by
  unfold G
  exact Finset.sum_eq_zero (fun x _ => by rw [mz_out A B x (by tauto), zero_mul])

theorem core : ∀ n : ℕ, ∀ A B : ℤ, ∀ e : ℕ, N n A B e false = G n A B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B e
  by_cases hAB : 0 ≤ A ∧ 0 ≤ B
  swap
  · rw [N_neg _ _ _ _ _ hAB, G_neg _ _ _ hAB]
  obtain ⟨hA, hB⟩ := hAB
  rcases n with _ | n
  · rw [N_zero, if_pos ⟨hA, hB⟩, G_eq 0 A B (A + B + 1).toNat (by omega)]
    rw [Finset.sum_eq_single 0]
    · rw [PN_zero, if_pos (by simp)]
      unfold mz
      push_cast
      omega
    · intro b _ hb
      rw [PN_zero, if_neg (by exact_mod_cast hb), mul_zero]
    · intro h0
      simp only [Finset.mem_range] at h0
      omega
  · have h1 := N_rec2 n A B e hA hB
    set K : ℕ := (A + B + 3).toNat with hK
    have hK' : A + B + 3 ≤ (K : ℤ) := by omega
    have hprev : (if n = 0 then 0 else N (n - 1) A B e false) =
        ∑ h ∈ range K, mz A B h * (if n = 0 then 0 else PN (n - 1) h false) := by
      split_ifs with hn
      · simp
      · rw [ih (n - 1) (by omega), G_eq _ _ _ K (by omega)]
    have n10 : ¬ ((1 : Fin 3) = 0) := by decide
    have n20 : ¬ ((2 : Fin 3) = 0) := by decide
    have n01 : ¬ ((0 : Fin 3) = 1) := by decide
    have n21 : ¬ ((2 : Fin 3) = 1) := by decide
    have n02 : ¬ ((0 : Fin 3) = 2) := by decide
    have n12 : ¬ ((1 : Fin 3) = 2) := by decide
    have hsum : ∑ a : Fin 3, N n (A + ca e a) (B + cb e a) (e + 1) false =
        ∑ h ∈ range K, (mz A B ((h : ℤ) - 1) + mz A B h + mz A B ((h : ℤ) + 1)) * PN n h false := by
      simp only [ih n (by omega)]
      rw [Fin.sum_univ_three]
      rcases Nat.mod_two_eq_zero_or_one e with he | he
      · rw [ca_e _ he, ca_e _ he, ca_e _ he, cb_e _ he, cb_e _ he, cb_e _ he]
        simp only [if_true, n10, n20, n01, n21, n02, n12, if_false]
        rw [G_eq _ _ _ K (by omega), G_eq _ _ _ K (by omega), G_eq _ _ _ K (by omega),
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [pw_even A B h hA hB (by positivity)]
        ring_nf
      · rw [ca_o _ he, ca_o _ he, ca_o _ he, cb_o _ he, cb_o _ he, cb_o _ he]
        simp only [if_true, n10, n20, n01, n21, n02, n12, if_false]
        rw [G_eq _ _ _ K (by omega), G_eq _ _ _ K (by omega), G_eq _ _ _ K (by omega),
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [pw_odd A B h hA hB (by positivity)]
        ring_nf
    rw [hsum, pieri (fun z => PN n z false) (PN_neg _ _ _ (by norm_num)) A B hA hB K hK', hprev] at h1
    have h2 : ∑ h ∈ range K, mz A B h * (PN n ((h : ℤ) - 1) false + PN n h false + PN n ((h : ℤ) + 1) false) =
        ∑ h ∈ range K, mz A B h * PN (n + 1) h false +
          ∑ h ∈ range K, mz A B h * (if n = 0 then 0 else PN (n - 1) h false) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [← PN_rec2 n h (by positivity)]
      ring
    rw [G_eq _ _ _ K (by omega)]
    linarith

/-! ## Links with the definitions of the statement -/

open OMA.S_oeis_a364367

lemma iv_congr {P P' : Prop} [Decidable P] [Decidable P'] (h : P ↔ P') : iv P = iv P' := by
  unfold iv; exact ite_iff h 1 0

lemma ext_lt {n : ℕ} (y : Fin n → Fin 3) (t : ℕ) (ht : t < n) : ext y t = y ⟨t, ht⟩ := by
  unfold ext; rw [dif_pos ht]

/-- the letter of a word, as an increment of a Motzkin path -/
def toW {n : ℕ} (c : Fin n → Fin 3) : Fin n → ℤ := fun j => ((c j).val : ℤ) - 1

lemma toW_inj (n : ℕ) : Function.Injective (@toW n) := by
  intro c c' h
  funext j
  have := congrFun h j
  simp only [toW, sub_left_inj, Nat.cast_inj] at this
  exact Fin.ext this

lemma sum_filter_lt {n : ℕ} (c : Fin n → Fin 3) (i : ℕ) (hi : i ≤ n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), toW c j = ∑ t ∈ range i, d (ext c t) := by
  rw [Finset.sum_filter]
  have : ∀ j : Fin n, (if j.val < i then toW c j else 0) =
      (fun t : ℕ => if t < i then d (ext c t) else 0) j.val := by
    intro j
    simp only [toW, d, ext_lt c j.val j.isLt]
  rw [Finset.sum_congr rfl (fun j _ => this j), Fin.sum_univ_eq_sum_range
    (fun t : ℕ => if t < i then d (ext c t) else 0) n, ← Finset.sum_filter]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma motzkin_iff {n : ℕ} (c : Fin n → Fin 3) :
    IsTopsidePeaklessMotzkin n (toW c) ↔ R n 0 false (ext c) := by
  have hv : ∀ j : Fin n, ((c j).val : ℤ) ≤ 2 := fun j => by have := (c j).isLt; omega
  have htot : ∑ j, toW c j = ∑ t ∈ range n, d (ext c t) := by
    rw [← sum_filter_lt c n le_rfl]
    congr 1
    ext j
    simp
  unfold IsTopsidePeaklessMotzkin R
  constructor
  · rintro ⟨-, h2, h3, h4⟩
    refine ⟨fun i hi => ?_, ?_, fun t ht => ?_, fun hf => absurd hf (by decide)⟩
    · rw [zero_add, ← sum_filter_lt c i hi]; exact h2 i hi
    · rw [zero_add, ← htot]; exact h3
    · rintro ⟨ha, hb⟩
      apply h4 ⟨t, by omega⟩ ⟨t + 1, ht⟩ rfl
      rw [ext_lt c t (by omega)] at ha
      rw [ext_lt c (t + 1) ht] at hb
      simp only [toW, ha, hb]
      norm_num
  · rintro ⟨h1, h2, h3, -⟩
    refine ⟨fun j => ?_, fun i hi => ?_, ?_, fun j k hjk => ?_⟩
    · have := (c j).isLt
      simp only [toW]
      omega
    · rw [sum_filter_lt c i hi]; simpa using h1 i hi
    · rw [htot]; simpa using h2
    · rintro ⟨ha, hb⟩
      apply h3 j.val (by omega)
      rw [ext_lt c j.val j.isLt, ext_lt c (j.val + 1) (by omega)]
      have hk : (⟨j.val + 1, by omega⟩ : Fin n) = k := Fin.ext hjk.symm
      rw [hk]
      simp only [toW] at ha hb
      constructor
      · apply Fin.ext; simp; omega
      · apply Fin.ext; simp; omega

open Classical in
lemma L2 (n : ℕ) : (A004148 n : ℤ) = PN n 0 false := by
  have hset : {w : Fin n → ℤ | IsTopsidePeaklessMotzkin n w} =
      toW '' {c : Fin n → Fin 3 | R n 0 false (ext c)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hw
      have hw1 := hw.1
      let c : Fin n → Fin 3 := fun j => ⟨(w j + 1).toNat, by rcases hw1 j with h | h | h <;> rw [h] <;> decide⟩
      have hc : toW c = w := by
        funext j
        simp only [toW, c]
        rcases hw1 j with h | h | h <;> rw [h] <;> decide
      refine ⟨c, ?_, hc⟩
      rw [← motzkin_iff, hc]
      exact hw
    · rintro ⟨c, hc, rfl⟩
      exact (motzkin_iff c).2 hc
  unfold A004148 PN
  rw [hset, Set.ncard_image_of_injective _ (toW_inj n), Finset.sum_boole]
  rw [show {c : Fin n → Fin 3 | R n 0 false (ext c)} =
    ((Finset.univ.filter (fun c : Fin n → Fin 3 => R n 0 false (ext c))) : Set (Fin n → Fin 3)) by
      ext c; simp]
  rw [Set.ncard_coe_finset]

/-- the Fibonaccian string with the reversed offsets y -/
def Phi {n : ℕ} (y : Fin n → Fin 3) : Fin n → ℕ := fun j => 3 * j.val + 1 + (y (Fin.rev j)).val

lemma Phi_inj (n : ℕ) : Function.Injective (@Phi n) := by
  intro y y' h
  funext i
  have := congrFun h (Fin.rev i)
  simp only [Phi, Fin.rev_rev, add_right_inj] at this
  exact Fin.ext this

lemma noconsec_iff {n : ℕ} (y : Fin n → Fin 3) :
    (∀ i j : Fin n, Phi y i + 1 ≠ Phi y j) ↔ ∀ t, t + 1 < n → ¬ (ext y t = 0 ∧ ext y (t + 1) = 2) := by
  constructor
  · intro H t ht ⟨h0, h2⟩
    have hri : Fin.rev (⟨n - 2 - t, by omega⟩ : Fin n) = ⟨t + 1, ht⟩ := by
      apply Fin.ext; simp [Fin.rev]; omega
    have hrj : Fin.rev (⟨n - 1 - t, by omega⟩ : Fin n) = ⟨t, by omega⟩ := by
      apply Fin.ext; simp [Fin.rev]; omega
    apply H ⟨n - 2 - t, by omega⟩ ⟨n - 1 - t, by omega⟩
    rw [ext_lt y t (by omega)] at h0
    rw [ext_lt y (t + 1) ht] at h2
    simp only [Phi, hri, hrj, h0, h2]
    simp only [Fin.val_zero, Fin.isValue]
    have : ((2 : Fin 3) : ℕ) = 2 := rfl
    rw [this]
    omega
  · intro H i j hij
    have hi := (y (Fin.rev i)).isLt
    have hj := (y (Fin.rev j)).isLt
    simp only [Phi] at hij
    have hne : i.val ≠ j.val := by
      intro h
      have hij' : i = j := Fin.ext h
      subst hij'
      omega
    have hji : j.val = i.val + 1 := by omega
    have hyi : (y (Fin.rev i)).val = 2 := by omega
    have hyj : (y (Fin.rev j)).val = 0 := by omega
    apply H (n - 1 - j.val) (by omega)
    have hrj : Fin.rev j = ⟨n - 1 - j.val, by omega⟩ := by apply Fin.ext; simp [Fin.rev]; omega
    have hri : Fin.rev i = ⟨n - 1 - j.val + 1, by omega⟩ := by apply Fin.ext; simp [Fin.rev]; omega
    rw [ext_lt y _ (by omega), ext_lt y _ (by omega), ← hrj, ← hri]
    exact ⟨Fin.ext hyj, Fin.ext hyi⟩

lemma term_val (q k : ℕ) (hk : 1 ≤ k) (a : Fin 3) (r : ℕ) (hr : r = 1 ∨ r = 2) :
    iv (Odd (q + 1)) * (iv (r + (k - 1) * 3 = 3 * (k - 1) + 1 + a.val) -
        iv (r + (k - 1) * 3 + 1 = 3 * (k - 1) + 1 + a.val)) +
      iv (Even (q + 1)) * (iv (k * 3 - r = 3 * (k - 1) + 1 + a.val) -
        iv (k * 3 + 1 - r = 3 * (k - 1) + 1 + a.val)) =
      if r = 1 then ca q a else cb q a := by
  have ha := a.isLt
  rw [iv_congr (show r + (k - 1) * 3 = 3 * (k - 1) + 1 + a.val ↔ a.val + 1 = r by omega),
    iv_congr (show r + (k - 1) * 3 + 1 = 3 * (k - 1) + 1 + a.val ↔ a.val = r by omega),
    iv_congr (show k * 3 - r = 3 * (k - 1) + 1 + a.val ↔ a.val + r = 2 by omega),
    iv_congr (show k * 3 + 1 - r = 3 * (k - 1) + 1 + a.val ↔ a.val + r = 3 by omega),
    iv_congr (show Odd (q + 1) ↔ q % 2 = 0 by rw [Nat.odd_iff]; omega),
    iv_congr (show Even (q + 1) ↔ q % 2 = 1 by rw [Nat.even_iff]; omega)]
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · rw [ca_e q hq, cb_e q hq]
    rcases hr with rfl | rfl <;> fin_cases a <;> simp [iv, hq]
  · rw [ca_o q hq, cb_o q hq]
    rcases hr with rfl | rfl <;> fin_cases a <;> simp [iv, hq]

lemma ballot_sum_eq {n : ℕ} (y : Fin n → Fin 3) (r : ℕ) (hr : r = 1 ∨ r = 2) :
    ∀ q, q ≤ n → ballotSum 3 n (Phi y) q r =
      ∑ t ∈ range q, (if r = 1 then ca t (ext y t) else cb t (ext y t)) := by
  intro q
  induction q with
  | zero =>
    intro _
    unfold ballotSum
    rw [Finset.Icc_eq_empty (by omega)]
    simp
  | succ q ih =>
    intro hq
    have hI : Finset.Icc (n + 1 - (q + 1)) n = insert (n - q) (Finset.Icc (n + 1 - q) n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n - q ∉ Finset.Icc (n + 1 - q) n := by simp only [Finset.mem_Icc]; omega
    unfold ballotSum
    rw [hI, Finset.sum_insert hnot]
    unfold ballotSum at ih
    rw [ih (by omega), Finset.sum_range_succ, add_comm]
    congr 1
    have hentry : entry (Phi y) (n - q) = 3 * (n - q - 1) + 1 + (ext y q).val := by
      unfold entry
      rw [dif_pos (by omega)]
      simp only [Phi]
      have hr' : Fin.rev (⟨n - q - 1, by omega⟩ : Fin n) = ⟨q, by omega⟩ := by
        apply Fin.ext; simp [Fin.rev]; omega
      rw [hr', ext_lt y q (by omega)]
    rw [hentry, show n + 1 - (n - q) = q + 1 by omega]
    exact term_val q (n - q) (by omega) (ext y q) r hr

lemma fib_iff {n : ℕ} (y : Fin n → Fin 3) :
    (IsFibonaccian 3 n (Phi y) ∧ IsBallotAdmissible 3 n (Phi y)) ↔ Q n 0 0 0 false (ext y) := by
  have hrange : ∀ j : Fin n, j.val * 3 + 1 ≤ Phi y j ∧ Phi y j ≤ (j.val + 1) * 3 := by
    intro j
    have := (y (Fin.rev j)).isLt
    simp only [Phi]
    omega
  unfold IsFibonaccian IsBallotAdmissible Q
  rw [noconsec_iff]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩
    refine ⟨fun i hi => ?_, h2, fun hf => absurd hf (by decide)⟩
    rcases i with _ | i
    · simp
    · have e1 := ballot_sum_eq y 1 (Or.inl rfl) (i + 1) hi
      have e2 := ballot_sum_eq y 2 (Or.inr rfl) (i + 1) hi
      simp only [if_true, show ¬ ((2 : ℕ) = 1) by decide, if_false] at e1 e2
      have b1 := h3 (i + 1) (by simp only [Finset.mem_Icc]; omega) 1 (by simp)
      have b2 := h3 (i + 1) (by simp only [Finset.mem_Icc]; omega) 2 (by simp)
      rw [e1] at b1
      rw [e2] at b2
      simp only [zero_add]
      exact ⟨b1, b2⟩
  · rintro ⟨h1, h2, -⟩
    refine ⟨⟨hrange, h2⟩, fun q hq r hr => ?_⟩
    simp only [Finset.mem_Icc] at hq hr
    have hr' : r = 1 ∨ r = 2 := by omega
    rw [ballot_sum_eq y r hr' q hq.2]
    have := h1 q hq.2
    simp only [zero_add] at this
    rcases hr' with rfl | rfl
    · simpa using this.1
    · simpa using this.2

open Classical in
lemma L1 (n : ℕ) :
    (Set.ncard {S : Fin n → ℕ | IsFibonaccian 3 n S ∧ IsBallotAdmissible 3 n S} : ℤ) = N n 0 0 0 false := by
  have hset : {S : Fin n → ℕ | IsFibonaccian 3 n S ∧ IsBallotAdmissible 3 n S} =
      Phi '' {y : Fin n → Fin 3 | Q n 0 0 0 false (ext y)} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hS
      have hr := hS.1.1
      let y : Fin n → Fin 3 := fun i =>
        ⟨S (Fin.rev i) - 3 * (Fin.rev i).val - 1, by have := hr (Fin.rev i); omega⟩
      have hy : Phi y = S := by
        funext j
        simp only [Phi, y, Fin.rev_rev]
        have := hr j
        omega
      refine ⟨y, ?_, hy⟩
      rw [← fib_iff, hy]
      exact hS
    · rintro ⟨y, hy, rfl⟩
      exact (fib_iff y).2 hy
  unfold N
  rw [hset, Set.ncard_image_of_injective _ (Phi_inj n), Finset.sum_boole]
  rw [show {y : Fin n → Fin 3 | Q n 0 0 0 false (ext y)} =
    ((Finset.univ.filter (fun y : Fin n → Fin 3 => Q n 0 0 0 false (ext y))) : Set (Fin n → Fin 3)) by
      ext c; simp]
  rw [Set.ncard_coe_finset]

lemma final (n : ℕ) :
    Set.ncard {S : Fin n → ℕ | IsFibonaccian 3 n S ∧ IsBallotAdmissible 3 n S} = A004148 n := by
  have h1 := L1 n
  have h2 := L2 n
  have h3 : N n 0 0 0 false = PN n 0 false := by
    rw [core, G_eq n 0 0 1 (by norm_num), Finset.sum_range_one]
    simp [mz]
  exact_mod_cast h1.trans (h3.trans h2.symm)

end OMA.A364367Aux

open OMA.S_oeis_a364367 in
theorem OMA.solution : type_of% @OMA.S_oeis_a364367.main := by
  intro n
  exact OMA.A364367Aux.final n

-- The statement statements/oeis-a364367.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
