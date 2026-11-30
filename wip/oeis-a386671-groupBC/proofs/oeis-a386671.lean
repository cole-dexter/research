import OMAStatements.S_oeis_a386671

namespace OMA.S_oeis_a386671

/-! ## Basic facts about one segment (group 0) -/

/-- The two legs of a segment have opposite parity. -/
lemma seg_odd_add {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : Odd (v.1 + v.2) := by
  sorry

/-- The length of a segment is odd. -/
lemma seg_k_odd {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : Odd k := by
  sorry

/-- Every prime factor of the length is coprime to the second leg. -/
lemma seg_coprime_snd {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : IsCoprime v.2 ((k : ℤ) ^ 2) := by
  sorry

/-! ## Group A: every prime factor is 1 mod 4 -/

lemma groupA {k : ℕ} (hk : IsTerm k) : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 1 := by
  sorry

/-! ## Group B: a walk has even length -/

lemma gB_sum_odd_parity : ∀ l : List ℤ, (∀ x ∈ l, Odd x) → (Even l.sum ↔ Even l.length) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    have ha : Odd a := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons]
    rw [Int.even_add, Nat.even_add_one, ht]
    have : ¬ Even a := Int.not_even_iff_odd.mpr ha
    tauto

lemma gB_congr_neg (v : ℤ × ℤ) : Congr v (-v.1, -v.2) := by
  left; simp [abs_neg]

lemma gB_sq_zero (a b : ℤ) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  exact ⟨pow_eq_zero_iff (by norm_num) |>.mp ha, pow_eq_zero_iff (by norm_num) |>.mp hb⟩

lemma gB_two_points (x1 x2 y1 y2 s1 s2 K : ℤ) (hs : (s1, s2) ≠ (0, 0))
    (hx : x1 ^ 2 + x2 ^ 2 = K) (hy : y1 ^ 2 + y2 ^ 2 = K)
    (hxs : (x1 + s1) ^ 2 + (x2 + s2) ^ 2 = K) (hys : (y1 + s1) ^ 2 + (y2 + s2) ^ 2 = K)
    (hne : (x1, x2) ≠ (y1, y2)) : x1 + y1 = -s1 ∧ x2 + y2 = -s2 := by
  have hd2 : 2 * ((x1 - y1) * s1 + (x2 - y2) * s2) = 0 := by
    linear_combination hxs - hx - hys + hy
  have hd : (x1 - y1) * s1 + (x2 - y2) * s2 = 0 := by linarith
  have hu : (x1 - y1) * (x1 + y1) + (x2 - y2) * (x2 + y2) = 0 := by
    linear_combination hx - hy
  have hus2 : 2 * ((x1 + y1 + s1) * s1 + (x2 + y2 + s2) * s2) = 0 := by
    linear_combination hxs - hx + hys - hy
  have hw1 : (x1 + y1 + s1) * s1 + (x2 + y2 + s2) * s2 = 0 := by linarith
  have hcross1 : ((x1 + y1) * s2 - (x2 + y2) * s1) * (x1 - y1) = 0 := by
    linear_combination s2 * hu - (x2 + y2) * hd
  have hcross2 : ((x1 + y1) * s2 - (x2 + y2) * s1) * (x2 - y2) = 0 := by
    linear_combination -(s1) * hu + (x1 + y1) * hd
  have hcross : (x1 + y1) * s2 - (x2 + y2) * s1 = 0 := by
    by_contra hc
    have e1 : x1 - y1 = 0 := (mul_eq_zero.mp hcross1).resolve_left hc
    have e2 : x2 - y2 = 0 := (mul_eq_zero.mp hcross2).resolve_left hc
    exact hne (by simp only [Prod.mk.injEq]; constructor <;> linarith)
  have hw2 : (x1 + y1 + s1) * s2 - (x2 + y2 + s2) * s1 = 0 := by
    linear_combination hcross
  have key : ((x1 + y1 + s1) ^ 2 + (x2 + y2 + s2) ^ 2) * (s1 ^ 2 + s2 ^ 2) = 0 := by
    linear_combination ((x1 + y1 + s1) * s1 + (x2 + y2 + s2) * s2) * hw1 +
      ((x1 + y1 + s1) * s2 - (x2 + y2 + s2) * s1) * hw2
  have hspos : s1 ^ 2 + s2 ^ 2 ≠ 0 := by
    intro h0
    apply hs
    obtain ⟨e1, e2⟩ := gB_sq_zero s1 s2 h0
    rw [e1, e2]
  have hw : (x1 + y1 + s1) ^ 2 + (x2 + y2 + s2) ^ 2 = 0 :=
    (mul_eq_zero.mp key).resolve_right hspos
  obtain ⟨h1, h2⟩ := gB_sq_zero _ _ hw
  constructor <;> linarith

lemma walk_even {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) : Even l.length := by
  obtain ⟨_, hseg, _, h1, h2⟩ := h
  have hodd : ∀ x ∈ l.map (fun v => v.1 + v.2), Odd x := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact seg_odd_add (hseg v hv)
  have hsum : (l.map (fun v => v.1 + v.2)).sum = 0 := by
    rw [List.sum_map_add, h1, h2]; simp
  have := (gB_sum_odd_parity _ hodd).mp (by rw [hsum]; exact ⟨0, by simp⟩)
  simpa using this

/-! ## Group C: a walk has length at least 6 -/

lemma walk_ne_two {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) : l.length ≠ 2 := by
  intro hl
  obtain ⟨_, _, hp, h1, h2⟩ := h
  match l, hl with
  | [v, w], _ =>
    simp at hp h1 h2
    apply hp
    left
    constructor
    · rw [show w.1 = -v.1 by linarith, abs_neg]
    · rw [show w.2 = -v.2 by linarith, abs_neg]

lemma walk_ne_four {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) : l.length ≠ 4 := by
  intro hl
  obtain ⟨_, hseg, hp, h1, h2⟩ := h
  match l, hl with
  | [a, b, c, d], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
    have ha := (hseg a (by simp)).1
    have hb := (hseg b (by simp)).1
    have hc := (hseg c (by simp)).1
    have hd := (hseg d (by simp)).1
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
      implies_true] at hp
    obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1 h2
    -- s = a + b
    by_cases hs : (a.1 + b.1, a.2 + b.2) = (0, 0)
    · simp only [Prod.mk.injEq] at hs
      apply hab; left
      constructor
      · rw [show b.1 = -a.1 by linarith, abs_neg]
      · rw [show b.2 = -a.2 by linarith, abs_neg]
    · -- points -a and c both lie on the circle and its translate by s
      by_cases hca : (-a.1, -a.2) = (c.1, c.2)
      · simp only [Prod.mk.injEq] at hca
        apply hac; left
        constructor
        · rw [← hca.1, abs_neg]
        · rw [← hca.2, abs_neg]
      · have := gB_two_points (-a.1) (-a.2) c.1 c.2 (a.1 + b.1) (a.2 + b.2) ((k : ℤ) ^ 2) hs
          (by linear_combination ha) hc (by linear_combination hb)
          (by linear_combination hd + (a.1 + b.1 + c.1 - d.1) * h1 + (a.2 + b.2 + c.2 - d.2) * h2)
          hca
        apply hbc; left
        constructor
        · rw [show c.1 = -b.1 by linarith, abs_neg]
        · rw [show c.2 = -b.2 by linarith, abs_neg]

lemma walk_ge_six {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) : 6 ≤ l.length := by
  obtain ⟨m, hm⟩ := walk_even h
  have h0 : l.length ≠ 0 := by
    intro h0; exact h.1 (List.length_eq_zero_iff.mp h0)
  have h2 := walk_ne_two h
  have h4 := walk_ne_four h
  omega

/-! ## Group D: at least four distinct prime factors -/

/-- The square root of `-1` modulo `k^2` attached to a segment `(a, b)`: `a / b`. -/
noncomputable def root (k : ℕ) (v : ℤ × ℤ) : ZMod (k ^ 2) :=
  (v.1 : ZMod (k ^ 2)) * (v.2 : ZMod (k ^ 2))⁻¹

/-- D0: the attached residue is a square root of `-1`. -/
lemma root_sq {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : root k v ^ 2 = -1 := by
  sorry

/-- D1: segments whose residues agree up to sign are congruent. -/
lemma congr_of_root {k : ℕ} {v w : ℤ × ℤ} (hv : IsSeg k v) (hw : IsSeg k w)
    (h : root k v = root k w ∨ root k v = -root k w) : Congr v w := by
  sorry

/-- D2: modulo an odd `n`, `-1` has at most `2 ^ ω(n)` square roots. -/
lemma card_sqrt_neg_one_le (n : ℕ) [NeZero n] (hn : Odd n) :
    (Finset.univ.filter (fun x : ZMod n => x ^ 2 = -1)).card ≤ 2 ^ n.primeFactors.card := by
  sorry

/-- D3: a walk of length `L` gives `2 L` distinct square roots of `-1` modulo `k ^ 2`. -/
lemma walk_two_mul_le {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) :
    2 * l.length ≤ 2 ^ k.primeFactors.card := by
  sorry

lemma groupD {k : ℕ} (hk : IsTerm k) : 4 ≤ k.primeFactors.card := by
  obtain ⟨l, hl⟩ := hk
  have h1 := walk_two_mul_le hl
  have h2 := walk_ge_six hl
  by_contra hc
  have hc' : k.primeFactors.card ≤ 3 := by omega
  have : 2 ^ k.primeFactors.card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hc'
  omega

end OMA.S_oeis_a386671

theorem OMA.solution : type_of% @OMA.S_oeis_a386671.main := by
  refine ⟨fun k hk => ⟨OMA.S_oeis_a386671.groupA hk, OMA.S_oeis_a386671.groupD hk⟩,
    fun k l hl => ⟨OMA.S_oeis_a386671.walk_even hl, OMA.S_oeis_a386671.walk_ge_six hl⟩⟩
