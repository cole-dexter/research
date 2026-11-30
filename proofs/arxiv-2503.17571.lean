import OMAStatements.S_arxiv_2503_17571

namespace OMA.Arxiv250317571Proof

open OMA.S_arxiv_2503_17571

/-- The hook pair assigned to the marked pair `a ≤ b`. -/
def hookOf (a b : ℕ) : HookPair :=
  if a < ((a + b) / 2 + 1) / 2 then .horizontal (a + 1) ((a + b) / 2 + 1 - a)
  else if a < (a + b) / 2 then
    .horizontal (a - ((a + b) / 2 + 1) / 2 + 1) ((a + b) / 2 - a + ((a + b) / 2 + 1) / 2)
  else .mixed (((a + b) / 2 + 2) / 2) (((a + b) / 2 + 2) / 2)

/-- Whether the extra part `2` is used. -/
def useTwo (a b : ℕ) : Prop :=
  ¬ a < ((a + b) / 2 + 1) / 2 ∧ (a < (a + b) / 2 ∨ (a + b) / 2 % 2 = 1)

instance (a b : ℕ) : Decidable (useTwo a b) := by unfold useTwo; infer_instance

/-- The extra small parts: `1` fixes the parity, `2` selects the second family. -/
def extra (a b : ℕ) : Finset ℕ :=
  (if (a + b) % 2 = 1 then {1} else ∅) ∪ (if useTwo a b then {2} else ∅)

def f (x : Finset ℕ × ℕ × ℕ) : Finset ℕ × HookPair :=
  (x.1 ∪ extra x.2.1 x.2.2, hookOf x.2.1 x.2.2)

theorem extra_sub (a b : ℕ) : ∀ z ∈ extra a b, z = 1 ∨ z = 2 := by
  intro z hz
  unfold extra at hz
  split_ifs at hz <;> simp at hz <;> omega

theorem weight_extra (a b : ℕ) :
    weight (extra a b) = (a + b) % 2 + (if useTwo a b then 2 else 0) := by
  unfold weight extra
  split_ifs with h1 h2 h2 <;> simp [h1] <;> omega

theorem required_hook (a b : ℕ) (hab : a ≤ b) :
    (hookOf a b).required + (if useTwo a b then 2 else 0) + (a + b) % 2 = a + b + 6 := by
  unfold hookOf
  by_cases h1 : a < ((a + b) / 2 + 1) / 2
  · rw [if_pos h1, if_neg (fun hu : useTwo a b => hu.1 h1)]
    simp only [HookPair.required]; omega
  · rw [if_neg h1]
    by_cases h2 : a < (a + b) / 2
    · rw [if_pos h2, if_pos (show useTwo a b from ⟨h1, Or.inl h2⟩)]
      simp only [HookPair.required]; omega
    · rw [if_neg h2]
      simp only [HookPair.required]
      rw [if_pos trivial]
      by_cases h3 : (a + b) / 2 % 2 = 1
      · rw [if_pos (show useTwo a b from ⟨h1, Or.inr h3⟩)]; omega
      · rw [if_neg (fun hu : useTwo a b => by rcases hu.2 with h | h <;> contradiction)]; omega

theorem allowed_hook (L a b : ℕ) (hab : a ≤ b) (hb : b + 4 ≤ L) : (hookOf a b).allowed L := by
  unfold hookOf
  split_ifs with h1 h2 <;> simp only [HookPair.allowed] <;> omega

theorem disjoint_extra (s : Finset ℕ) (hs : ∀ z ∈ s, 3 ≤ z) (a b : ℕ) :
    Disjoint s (extra a b) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have := hs z hz
  rcases extra_sub a b z hz' with rfl | rfl <;> omega

theorem odd_form (L z : ℕ) (hz : 0 < z) (hzL : z < 2 * L) : ∃ k i : ℕ, i < L ∧ z = 2 ^ k * (2 * i + 1) := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (show z ≠ 0 by omega)
  obtain ⟨i, rfl⟩ := hm
  refine ⟨k, i, ?_, he⟩
  have : 2 * i + 1 ≤ z := by
    rw [he]; exact Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem mapsTo (L n : ℕ) : Set.MapsTo f (distinctPairs L n) (oddPairs L n) := by
  rintro ⟨s, a, b⟩ ⟨hab, hb, hs, hw⟩
  simp only at hab hb hs hw
  refine ⟨allowed_hook L a b hab hb, ?_, ?_⟩
  · show weight (s ∪ extra a b) + (hookOf a b).required = n
    have hd := disjoint_extra s (fun z hz => (hs z hz).1) a b
    unfold weight at hw ⊢
    rw [Finset.sum_union hd]
    have := weight_extra a b
    have := required_hook a b hab
    unfold weight at *
    omega
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · have := hs z h
      exact odd_form L z (by omega) (by omega)
    · rcases extra_sub a b z h with rfl | rfl
      · exact ⟨0, 0, by omega, rfl⟩
      · exact ⟨1, 0, by omega, rfl⟩

theorem recover_s (s : Finset ℕ) (hs : ∀ z ∈ s, 3 ≤ z) (a b : ℕ) :
    (s ∪ extra a b).filter (fun z => 3 ≤ z) = s := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨h | h, h3⟩
    · exact h
    · rcases extra_sub a b z h with rfl | rfl <;> omega
  · intro h; exact ⟨Or.inl h, hs z h⟩

theorem two_mem (s : Finset ℕ) (hs : ∀ z ∈ s, 3 ≤ z) (a b : ℕ) :
    2 ∈ s ∪ extra a b ↔ useTwo a b := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · have := hs 2 h; omega
    · unfold extra at h
      by_contra hu
      rw [if_neg hu] at h
      split_ifs at h <;> simp at h
  · intro hu
    apply Finset.mem_union_right
    unfold extra; rw [if_pos hu]; simp

theorem injOn (L n : ℕ) : Set.InjOn f (distinctPairs L n) := by
  rintro ⟨s, a, b⟩ ⟨hab, hb, hs, hw⟩ ⟨s', a', b'⟩ ⟨hab', hb', hs', hw'⟩ heq
  simp only at hab hb hs hw hab' hb' hs' hw'
  simp only [f, Prod.mk.injEq] at heq
  obtain ⟨ht, hh⟩ := heq
  have hs3 : ∀ z ∈ s, 3 ≤ z := fun z hz => (hs z hz).1
  have hs3' : ∀ z ∈ s', 3 ≤ z := fun z hz => (hs' z hz).1
  have hss : s = s' := by
    rw [← recover_s s hs3 a b, ← recover_s s' hs3' a' b', ht]
  subst hss
  have hsum : a + b = a' + b' := by omega
  have hu : useTwo a b ↔ useTwo a' b' := by
    rw [← two_mem s hs3 a b, ← two_mem s hs3' a' b', ht]
  have haa : a = a' := by
    unfold hookOf at hh
    unfold useTwo at hu
    rw [← hsum] at hh hu
    split_ifs at hh with h1 h2 h3 h4 h5 h6 h7 h8 <;> simp only [HookPair.horizontal.injEq,
      HookPair.mixed.injEq, reduceCtorEq] at hh <;> omega
  subst haa
  have hbb : b = b' := by omega
  subst hbb
  rfl

end OMA.Arxiv250317571Proof

open OMA.S_arxiv_2503_17571 OMA.Arxiv250317571Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_17571.main := by
  intro L n _
  exact Set.encard_le_encard_of_injOn (mapsTo L n) (injOn L n)
