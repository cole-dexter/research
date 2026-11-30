import OMAStatements.S_oeis_a083480

namespace A083480Proof
open OMA.S_oeis_a083480 Polynomial

lemma gauss_zero_right (k : ℕ) : gauss k 0 = 1 := by cases k <;> rfl

lemma gauss_succ (k m : ℕ) :
    gauss (k + 1) (m + 1) = gauss k m + X ^ (m + 1) * gauss k (m + 1) := rfl

lemma gauss_eq_zero : ∀ k m : ℕ, k < m → gauss k m = 0
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (by omega)
  | k + 1, m + 1, h => by
    rw [gauss_succ, gauss_eq_zero k m (by omega), gauss_eq_zero k (m + 1) (by omega)]; simp

lemma gauss_self : ∀ k : ℕ, gauss k k = 1
  | 0 => rfl
  | k + 1 => by rw [gauss_succ, gauss_self k, gauss_eq_zero k (k + 1) (by omega)]; simp

lemma gauss_one : ∀ k : ℕ, gauss (k + 1) 1 = X ^ k + gauss k 1
  | 0 => by rw [gauss_succ 0 0, gauss_self, gauss_eq_zero 0 1 (by omega)]; simp
  | k + 1 => by
    rw [gauss_succ (k + 1) 0]
    conv_lhs => rw [gauss_one k]
    conv_rhs => rw [gauss_succ k 0]
    rw [gauss_zero_right, gauss_zero_right]
    ring

lemma gauss_Q : ∀ m k N : ℕ, N = k + m →
    gauss (N + 1) (m + 1) = X ^ k * gauss N m + gauss N (m + 1)
  | 0, k, N, h => by subst h; rw [gauss_one, gauss_zero_right]; simp
  | m + 1, 0, N, h => by
    subst h
    rw [zero_add, gauss_self, gauss_self, gauss_eq_zero (m + 1) (m + 1 + 1) (by omega)]; simp
  | m + 1, k + 1, N, h => by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨k + m + 1, by omega⟩
    have h2 := gauss_Q m (k + 1) N' (by omega)
    have h3 := gauss_Q (m + 1) k N' (by omega)
    rw [gauss_succ (N' + 1) (m + 1)]
    conv_lhs => rw [h2, h3]
    conv_rhs => rw [gauss_succ N' m, gauss_succ N' (m + 1)]
    ring

/-- the key polynomial identity -/
lemma gauss_key (a b : ℕ) :
    gauss (a + b + 1 + 1) (a + 1) + gauss (a + b) a =
      gauss (a + b + 1) a + gauss (a + b + 1) (a + 1) + X ^ (a + b + 1) * gauss (a + b) a := by
  have hQ := gauss_Q a b (a + b) (by omega)
  rw [gauss_succ (a + b + 1) a]
  conv_lhs => rw [hQ]
  conv_rhs => rw [gauss_succ (a + b) a]
  ring

end A083480Proof

namespace A083480Proof
open OMA.S_oeis_a083480 Polynomial

/-- partitions of n fitting in an a by b box (parts at most a, at most b parts) -/
noncomputable def box (n a b : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n =>
    p.parts.sup ≤ a ∧ Multiset.card p.parts ≤ b)).card

lemma parts_eq_zero_iff {n : ℕ} (p : Nat.Partition n) : p.parts = 0 ↔ n = 0 := by
  constructor
  · intro h; rw [← p.parts_sum, h]; simp
  · intro h
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have h1 := p.parts_pos hx
    have h2 := Multiset.le_sum_of_mem hx
    rw [p.parts_sum] at h2; omega

lemma card_filter_split {α : Type*} (s : Finset α) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] :
    (s.filter P).card = (s.filter (fun x => P x ∧ Q x)).card +
      (s.filter (fun x => P x ∧ ¬ Q x)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := s.filter P) Q, Finset.filter_filter,
    Finset.filter_filter]

lemma box_base (n a b : ℕ) (h : a = 0 ∨ b = 0) : box n a b = if n = 0 then 1 else 0 := by
  unfold box
  split_ifs with hn
  · subst hn
    rw [Finset.filter_true_of_mem]
    · simp
    · intro p _
      rw [(parts_eq_zero_iff p).2 rfl]; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have hne : p.parts ≠ 0 := fun h0 => hn ((parts_eq_zero_iff p).1 h0)
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    rcases h with h | h
    · have h1 := p.parts_pos hx
      have h2 := Multiset.le_sup hx
      omega
    · have := Multiset.card_pos_iff_exists_mem.2 ⟨x, hx⟩
      omega

/-- remove one copy of a part -/
def erasePart {n : ℕ} (p : Nat.Partition n) (c : ℕ) (h : c ∈ p.parts) :
    Nat.Partition (n - c) where
  parts := p.parts.erase c
  parts_pos := fun hi => p.parts_pos (Multiset.mem_of_mem_erase hi)
  parts_sum := by
    have := Multiset.sum_erase h
    rw [p.parts_sum] at this; omega

/-- add one part -/
def consPart {m : ℕ} (q : Nat.Partition m) (c n : ℕ) (hc : 0 < c) (h : m + c = n) :
    Nat.Partition n where
  parts := c ::ₘ q.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.1 hi with rfl | hi
    · exact hc
    · exact q.parts_pos hi
  parts_sum := by rw [Multiset.sum_cons, q.parts_sum]; omega

lemma box_rec (n a b : ℕ) :
    box n (a + 1) (b + 1) = box n a (b + 1) +
      (if a + 1 ≤ n then box (n - (a + 1)) (a + 1) b else 0) := by
  unfold box
  rw [card_filter_split _ _ (fun p : Nat.Partition n => a + 1 ∈ p.parts), add_comm]
  congr 1
  · congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h2⟩
      rw [Multiset.sup_le] at h1 ⊢
      intro x hx
      have := h1 x hx
      have : x ≠ a + 1 := fun e => h3 (e ▸ hx)
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨by omega, h2⟩, fun hm => ?_⟩
      have := Multiset.le_sup hm
      omega
  · split_ifs with hn
    · refine Finset.card_bij' (fun p hp => erasePart p (a + 1) (Finset.mem_filter.1 hp).2.2)
        (fun q _ => consPart q (a + 1) n (by omega) (by omega)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, ⟨h1, h2⟩, h3⟩ := Finset.mem_filter.1 hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, erasePart]
        refine ⟨?_, ?_⟩
        · rw [Multiset.sup_le] at h1 ⊢
          exact fun x hx => h1 x (Multiset.mem_of_mem_erase hx)
        · have := Multiset.card_erase_add_one h3; omega
      · intro q hq
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, consPart]
        refine ⟨⟨?_, ?_⟩, Multiset.mem_cons_self _ _⟩
        · rw [Multiset.sup_cons]; exact sup_le le_rfl (by omega)
        · rw [Multiset.card_cons]; omega
      · intro p hp
        apply Nat.Partition.ext
        simp only [consPart, erasePart]
        exact Multiset.cons_erase (Finset.mem_filter.1 hp).2.2
      · intro q hq
        apply Nat.Partition.ext
        simp only [consPart, erasePart]
        exact Multiset.erase_cons_head _ _
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro p _ ⟨_, hm⟩
      have := Multiset.le_sum_of_mem hm
      rw [p.parts_sum] at this; omega

lemma box_eq_coeff : ∀ s a b n : ℕ, a + b = s → box n a b = (gauss (a + b) a).coeff n
  | s, 0, b, n, _ => by
    rw [box_base n 0 b (Or.inl rfl), zero_add, gauss_zero_right, coeff_one]
  | s, a + 1, 0, n, _ => by
    rw [box_base n (a + 1) 0 (Or.inr rfl), add_zero, gauss_self, coeff_one]
  | 0, a + 1, b + 1, n, h => absurd h (by omega)
  | s + 1, a + 1, b + 1, n, h => by
    rw [box_rec, box_eq_coeff s a (b + 1) n (by omega)]
    have e : a + 1 + (b + 1) = (a + (b + 1)) + 1 := by omega
    rw [e, gauss_succ, coeff_add, coeff_X_pow_mul']
    congr 1
    split_ifs with hn
    · rw [box_eq_coeff s (a + 1) b (n - (a + 1)) (by omega)]
      congr 2; omega
    · rfl

lemma box_eq (n a b : ℕ) : box n a b = (gauss (a + b) a).coeff n :=
  box_eq_coeff _ a b n rfl

end A083480Proof

namespace A083480Proof
open OMA.S_oeis_a083480 Polynomial

/-- partitions of n with largest part a+1 and exactly b+1 parts -/
noncomputable def ecount (n a b : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n =>
    p.parts.sup = a + 1 ∧ Multiset.card p.parts = b + 1)).card

lemma card_congr_univ {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ x, P x ↔ Q x) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  rw [Finset.filter_congr (fun x _ => h x)]

lemma ecount_add (n a b : ℕ) :
    ecount n a b + box n a (b + 1) + box n (a + 1) b = box n (a + 1) (b + 1) + box n a b := by
  have h1 := card_filter_split Finset.univ
    (fun p : Nat.Partition n => p.parts.sup ≤ a + 1 ∧ Multiset.card p.parts ≤ b + 1)
    (fun p => p.parts.sup ≤ a)
  have h2 := card_filter_split Finset.univ
    (fun p : Nat.Partition n => (p.parts.sup ≤ a + 1 ∧ Multiset.card p.parts ≤ b + 1) ∧
      ¬ p.parts.sup ≤ a)
    (fun p => Multiset.card p.parts ≤ b)
  have h3 := card_filter_split Finset.univ
    (fun p : Nat.Partition n => p.parts.sup ≤ a + 1 ∧ Multiset.card p.parts ≤ b)
    (fun p => p.parts.sup ≤ a)
  have e1 := card_congr_univ
    (fun p : Nat.Partition n => (p.parts.sup ≤ a + 1 ∧ Multiset.card p.parts ≤ b + 1) ∧
      p.parts.sup ≤ a)
    (fun p => p.parts.sup ≤ a ∧ Multiset.card p.parts ≤ b + 1) (fun p => by omega)
  have e2 := card_congr_univ
    (fun p : Nat.Partition n => ((p.parts.sup ≤ a + 1 ∧ Multiset.card p.parts ≤ b + 1) ∧
      ¬ p.parts.sup ≤ a) ∧ ¬ Multiset.card p.parts ≤ b)
    (fun p => p.parts.sup = a + 1 ∧ Multiset.card p.parts = b + 1) (fun p => by omega)
  have e3 := card_congr_univ
    (fun p : Nat.Partition n => ((p.parts.sup ≤ a + 1 ∧ Multiset.card p.parts ≤ b + 1) ∧
      ¬ p.parts.sup ≤ a) ∧ Multiset.card p.parts ≤ b)
    (fun p => (p.parts.sup ≤ a + 1 ∧ Multiset.card p.parts ≤ b) ∧ ¬ p.parts.sup ≤ a)
    (fun p => by omega)
  have e4 := card_congr_univ
    (fun p : Nat.Partition n => (p.parts.sup ≤ a + 1 ∧ Multiset.card p.parts ≤ b) ∧
      p.parts.sup ≤ a)
    (fun p => p.parts.sup ≤ a ∧ Multiset.card p.parts ≤ b) (fun p => by omega)
  unfold ecount box
  omega

lemma ecount_eq (n a b : ℕ) : ecount n a b = (X ^ (a + b + 1) * gauss (a + b) a).coeff n := by
  have h := ecount_add n a b
  have hk := congrArg (fun p => Polynomial.coeff p n) (gauss_key a b)
  simp only [coeff_add] at hk
  rw [box_eq, box_eq, box_eq, box_eq] at h
  have e1 : a + (b + 1) = a + b + 1 := by omega
  have e2 : a + 1 + b = a + b + 1 := by omega
  have e3 : a + 1 + (b + 1) = a + b + 1 + 1 := by omega
  rw [e1, e2, e3] at h
  omega

lemma one_le_sup_card {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition n) :
    1 ≤ p.parts.sup ∧ 1 ≤ Multiset.card p.parts := by
  have hne : p.parts ≠ 0 := fun h0 => by have := (parts_eq_zero_iff p).1 h0; omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have h1 := p.parts_pos hx
  have h2 := Multiset.le_sup hx
  have := Multiset.card_pos_iff_exists_mem.2 ⟨x, hx⟩
  omega

/-- the partition count of the conjecture -/
noncomputable def dcount (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n =>
    (n : ℤ) - (p.parts.sup : ℕ) - (Multiset.card p.parts : ℤ) + 1 = k)).card

lemma dcount_eq_zero (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) : dcount n k = 0 := by
  unfold dcount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have := one_le_sup_card hn p
  omega

lemma dcount_eq_sum (n k : ℕ) (hk : k < n) :
    dcount n k = ∑ a ∈ Finset.range (n - 1 - k + 1), ecount n a (n - 1 - k - a) := by
  have hn : 1 ≤ n := by omega
  unfold dcount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Nat.Partition n => p.parts.sup - 1)
    (t := Finset.range (n - 1 - k + 1))]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.filter_filter]
    unfold ecount
    apply card_congr_univ
    intro p
    have := one_le_sup_card hn p
    omega
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_range, Set.mem_Iio]
    have := one_le_sup_card hn p
    omega

lemma dcount_eq_coeff (n k : ℕ) (hk : k < n) :
    dcount n k = (∑ m ∈ Finset.range (n - 1 - k + 1), gauss (n - 1 - k) m).coeff k := by
  rw [dcount_eq_sum n k hk, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  rw [ecount_eq]
  have e : a + (n - 1 - k - a) = n - 1 - k := by omega
  rw [e, coeff_X_pow_mul', if_pos (by omega)]
  congr 1; omega

lemma dcount_eq_box (n k : ℕ) (hk : k < n) :
    dcount n k = ∑ a ∈ Finset.range (n - 1 - k + 1), box k a (n - 1 - k - a) := by
  rw [dcount_eq_coeff n k hk, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  rw [box_eq]
  congr 2; omega

end A083480Proof

namespace A083480Proof
open OMA.S_oeis_a083480 Polynomial

lemma sum_filter_pos (s : Multiset ℕ) : (s.filter (fun y => 0 < y)).sum = s.sum := by
  conv_rhs => rw [← Multiset.filter_add_not (fun y => 0 < y) s]
  rw [Multiset.sum_add]
  have : (s.filter (fun y => ¬ 0 < y)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro x hx
    have := (Multiset.mem_filter.1 hx).2
    omega
  rw [this, add_zero]

/-- remove one cell from the part c -/
def shrinkPart {i : ℕ} (p : Nat.Partition (i + 1)) (c : ℕ) (h : c ∈ p.parts) :
    Nat.Partition i where
  parts := ((c - 1) ::ₘ p.parts.erase c).filter (fun y => 0 < y)
  parts_pos := fun hy => (Multiset.mem_filter.1 hy).2
  parts_sum := by
    rw [sum_filter_pos, Multiset.sum_cons]
    have := Multiset.sum_erase h
    have h1 := p.parts_pos h
    rw [p.parts_sum] at this
    omega

lemma box_shrink (i a b : ℕ) (h : box (i + 1) a b ≠ 0) : box i a b ≠ 0 := by
  unfold box at h ⊢
  rw [← Nat.pos_iff_ne_zero, Finset.card_pos] at h ⊢
  obtain ⟨p, hp⟩ := h
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hp
  have hne : p.parts ≠ 0 := fun h0 => by have := (parts_eq_zero_iff p).1 h0; omega
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
  refine ⟨shrinkPart p c hc, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, shrinkPart]
  refine ⟨?_, ?_⟩
  · rw [Multiset.sup_le] at h1 ⊢
    intro x hx
    have hx' := (Multiset.mem_filter.1 hx).1
    rcases Multiset.mem_cons.1 hx' with rfl | hx'
    · have := h1 c hc; omega
    · exact h1 x (Multiset.mem_of_mem_erase hx')
  · have h3 := Multiset.card_le_card (Multiset.filter_le (fun y => 0 < y)
      ((c - 1) ::ₘ p.parts.erase c))
    have h4 := Multiset.card_erase_add_one hc
    rw [Multiset.card_cons] at h3
    omega

lemma box_mono (i a b : ℕ) (h : box i a b ≠ 0) : box i a (b + 1) ≠ 0 := by
  unfold box at h ⊢
  rw [← Nat.pos_iff_ne_zero] at h ⊢
  refine lt_of_lt_of_le h (Finset.card_le_card ?_)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

lemma dcount_step (n j : ℕ) (hn : 1 ≤ n) (h : dcount n (j + 1) ≠ 0) : dcount n j ≠ 0 := by
  by_cases hj : j + 1 < n
  · rw [dcount_eq_box n (j + 1) hj] at h
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.mem_range] at ha
    have h1 := box_mono _ _ _ (box_shrink _ _ _ hne)
    rw [dcount_eq_box n j (by omega)]
    have e : n - 1 - (j + 1) - a + 1 = n - 1 - j - a := by omega
    rw [e] at h1
    rw [← Nat.pos_iff_ne_zero] at h1 ⊢
    refine lt_of_lt_of_le h1 ?_
    exact Finset.single_le_sum (f := fun a => box j a (n - 1 - j - a)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  · exact absurd (dcount_eq_zero n (j + 1) hn (by omega)) h

lemma dcount_mono (n : ℕ) (hn : 1 ≤ n) : ∀ i j : ℕ, i ≤ j → dcount n j ≠ 0 → dcount n i ≠ 0 := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact id
  | succ j _ ih => exact fun h => ih (dcount_step n j hn h)

lemma filter_getD (l : List ℕ)
    (hp : ∀ i j : ℕ, i ≤ j → l.getD j 0 ≠ 0 → l.getD i 0 ≠ 0) :
    ∀ k : ℕ, (l.filter (fun x => x ≠ 0)).getD k 0 = l.getD k 0 := by
  induction l with
  | nil => intro k; simp
  | cons x t ih =>
    have hp' : ∀ i j : ℕ, i ≤ j → t.getD j 0 ≠ 0 → t.getD i 0 ≠ 0 := by
      intro i j hij h
      have := hp (i + 1) (j + 1) (by omega)
      simpa using this h
    intro k
    by_cases hx : x = 0
    · have hall : ∀ j, t.getD j 0 = 0 := by
        intro j
        by_contra hj
        have := hp 0 (j + 1) (by omega) (by simpa using hj)
        simp [hx] at this
      have hnil : t.filter (fun x => x ≠ 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have := hall j
        rw [List.getD_eq_getElem _ _ hj] at this
        simp [this]
      rw [List.filter_cons_of_neg (by simp [hx]), hnil]
      cases k with
      | zero => simp [hx]
      | succ k =>
        have := hall k
        simp only [List.getD_cons_succ, List.getD_nil]
        exact this.symm
    · rw [List.filter_cons_of_pos (by simp [hx])]
      cases k with
      | zero => simp
      | succ k => simpa using ih hp' k

lemma rev_getD (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    (A049597row (n - 1)).reverse.getD j 0 = dcount n j := by
  by_cases hj : j < n
  · have hlen : (A049597row (n - 1)).reverse.length = n := by
      simp [A049597row]; omega
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_reverse]
    simp only [A049597row, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    rw [dcount_eq_coeff n j hj, A049597]
    have e1 : n - 1 + 1 - 1 - j = n - 1 - j := by omega
    rw [e1]
    congr 1; omega
  · rw [dcount_eq_zero n j hn (by omega), List.getD_eq_default]
    simp [A049597row]; omega

end A083480Proof

open OMA.S_oeis_a083480 in
theorem OMA.solution : type_of% @OMA.S_oeis_a083480.main := by
  intro n hn k
  show (row n).getD k 0 = A083480Proof.dcount n k
  unfold row
  rw [A083480Proof.filter_getD _ ?_ k, A083480Proof.rev_getD n hn k]
  intro i j hij h
  rw [A083480Proof.rev_getD n hn] at h ⊢
  exact A083480Proof.dcount_mono n hn i j hij h

-- The statement statements/oeis-a083480.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
