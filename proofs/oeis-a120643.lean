import OMAStatements.S_oeis_a120643

/-!
Proof that column 1 of A120643 equals A007059 (compositions with strictly largest first part).
Fractal initial sequences grow by exactly two extensions (a new value or a copy of the entry at
position |trim l|), the count A n t of those ending in 1 with |trim| = t satisfies a binomial
recursion, which is matched by sums of bounded compositions P M s r; the latter identity follows
from lowering every part by one.
-/

namespace OMA.S_oeis_a120643.Aux

open OMA.S_oeis_a120643

theorem trim_append (l : List ℕ) (x : ℕ) :
    trim (l ++ [x]) = if x ∈ l then trim l ++ [x] else trim l := by
  unfold trim
  rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  have h1 : (List.range l.length).filterMap (fun i =>
      if (l ++ [x]).getD i 0 ∈ (l ++ [x]).take i then some ((l ++ [x]).getD i 0) else none) =
      (List.range l.length).filterMap (fun i =>
      if l.getD i 0 ∈ l.take i then some (l.getD i 0) else none) := by
    apply List.filterMap_congr
    intro i hi
    rw [List.mem_range] at hi
    have e1 : (l ++ [x]).getD i 0 = l.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    have e2 : (l ++ [x]).take i = l.take i := by
      rw [List.take_append_of_le_length (le_of_lt hi)]
    rw [e1, e2]
  rw [h1]
  have e3 : (l ++ [x]).getD l.length 0 = x := by simp [List.getD_eq_getElem?_getD]
  have e4 : (l ++ [x]).take l.length = l := by simp
  simp only [List.filterMap_cons, List.filterMap_nil, e3, e4]
  split_ifs <;> simp


theorem trim_nil : trim [] = [] := by simp [trim]

theorem length_trim_lt (l : List ℕ) (hl : l ≠ []) : (trim l).length < l.length := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l x ih =>
    rw [trim_append]
    rcases eq_or_ne l [] with rfl | h
    · simp [trim_nil]
    · have := ih h
      split_ifs <;> simp <;> omega

theorem length_trim_le (l : List ℕ) : (trim l).length ≤ l.length := by
  rcases eq_or_ne l [] with rfl | h
  · simp [trim_nil]
  · exact le_of_lt (length_trim_lt l h)

/-- maximum of a list -/
def mx (l : List ℕ) : ℕ := l.foldr max 0

theorem prefix_snoc_iff (a l : List ℕ) (x : ℕ) (h : a.length < l.length) :
    a ++ [x] <+: l ++ [x] ↔ a <+: l ∧ l.getD a.length 0 = x := by
  rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take]
  have e : (l ++ [x]).take (a ++ [x]).length = l.take a.length ++ [l.getD a.length 0] := by
    rw [List.length_append, List.length_singleton,
      List.take_append_of_le_length (by omega), List.take_add_one]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rw [e]
  constructor
  · intro h'
    have := List.append_inj h' (by simp; omega)
    exact ⟨this.1, by simpa using this.2.symm⟩
  · rintro ⟨h1, h2⟩
    rw [← h1, h2]

theorem prefix_snoc_iff' (a l : List ℕ) (x : ℕ) (h : a.length ≤ l.length) :
    a <+: l ++ [x] ↔ a <+: l := by
  rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take, List.take_append_of_le_length h]

theorem isFI_append (l : List ℕ) (x : ℕ) :
    IsFractalInit (l ++ [x]) ↔
      IsFractalInit l ∧ x ≤ mx l + 1 ∧ (x ∈ l → l.getD (trim l).length 0 = x) := by
  have hb : (∀ i ∈ Finset.range (l ++ [x]).length,
      (l ++ [x]).getD i 0 ≤ ((l ++ [x]).take i).foldr max 0 + 1) ↔
      (∀ i ∈ Finset.range l.length, l.getD i 0 ≤ (l.take i).foldr max 0 + 1) ∧
        x ≤ mx l + 1 := by
    simp only [List.length_append, List.length_singleton, Finset.range_add_one,
      Finset.forall_mem_insert]
    have e3 : (l ++ [x]).getD l.length 0 = x := by simp [List.getD_eq_getElem?_getD]
    have e4 : (l ++ [x]).take l.length = l := by simp
    rw [e3, e4]
    have hc : (∀ i ∈ Finset.range l.length,
        (l ++ [x]).getD i 0 ≤ ((l ++ [x]).take i).foldr max 0 + 1) ↔
        (∀ i ∈ Finset.range l.length, l.getD i 0 ≤ (l.take i).foldr max 0 + 1) := by
      apply forall₂_congr
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
        List.take_append_of_le_length (le_of_lt hi), ← List.getD_eq_getElem?_getD]
    rw [hc, mx]
    tauto
  unfold IsFractalInit
  rw [hb, trim_append]
  by_cases hx : x ∈ l
  · have hlt := length_trim_lt l (List.ne_nil_of_mem hx)
    rw [if_pos hx, prefix_snoc_iff _ _ _ hlt]
    tauto
  · rw [if_neg hx, prefix_snoc_iff' _ _ _ (length_trim_le l)]
    tauto


theorem mx_append (l : List ℕ) (x : ℕ) : mx (l ++ [x]) = max (mx l) x := by
  unfold mx
  rw [List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil, Nat.max_zero]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, ih]; omega

theorem mx_nil : mx [] = 0 := rfl

theorem le_mx (l : List ℕ) (y : ℕ) (hy : y ∈ l) : y ≤ mx l := by
  induction l using List.reverseRecOn with
  | nil => simp at hy
  | append_singleton l x ih =>
    rw [mx_append]
    rcases List.mem_append.mp hy with h | h
    · exact le_trans (ih h) (le_max_left _ _)
    · simp at h; subst h; exact le_max_right _ _

/-- Good lists: positive entries, fractal initial. -/
def Gd (l : List ℕ) : Prop := IsFractalInit l ∧ ∀ y ∈ l, 1 ≤ y

theorem isFI_nil : IsFractalInit [] := by
  refine ⟨by simp, ?_⟩
  rw [trim_nil]

theorem Gd_append (l : List ℕ) (x : ℕ) :
    Gd (l ++ [x]) ↔ Gd l ∧ 1 ≤ x ∧ x ≤ mx l + 1 ∧ (x ∈ l → l.getD (trim l).length 0 = x) := by
  unfold Gd
  rw [isFI_append]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, fun y hy => h4 y (Or.inl hy)⟩, h4 x (Or.inr rfl), h2, h3⟩
  · rintro ⟨⟨h1, h4⟩, hx, h2, h3⟩
    refine ⟨⟨h1, h2, h3⟩, ?_⟩
    rintro y (hy | rfl)
    · exact h4 y hy
    · exact hx

theorem Gd_mx_le (l : List ℕ) (h : Gd l) : mx l ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [mx_nil]
  | append_singleton l x ih =>
    rw [Gd_append] at h
    rw [mx_append, List.length_append, List.length_singleton]
    have := ih h.1
    omega

theorem Gd_cover (l : List ℕ) (h : Gd l) : ∀ y, 1 ≤ y → y ≤ mx l → y ∈ l := by
  induction l using List.reverseRecOn with
  | nil => intro y h1 h2; simp [mx_nil] at h2; omega
  | append_singleton l x ih =>
    rw [Gd_append] at h
    intro y h1 h2
    rw [mx_append] at h2
    rcases le_or_gt y (mx l) with h3 | h3
    · exact List.mem_append_left _ (ih h.1 y h1 h3)
    · have : y = x := by omega
      subst this; simp

/-- the copy value -/
def cp (l : List ℕ) : ℕ := l.getD (trim l).length 0

theorem cp_mem (l : List ℕ) (hl : l ≠ []) : cp l ∈ l := by
  unfold cp
  have := length_trim_lt l hl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  simp

theorem Gd_append_iff (l : List ℕ) (hl : l ≠ []) (hg : Gd l) (x : ℕ) :
    Gd (l ++ [x]) ↔ x = mx l + 1 ∨ x = cp l := by
  rw [Gd_append]
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    by_cases hx : x ∈ l
    · exact Or.inr (h3 hx).symm
    · left
      by_contra hne
      exact hx (Gd_cover l hg x h1 (by omega))
  · rintro (rfl | rfl)
    · refine ⟨hg, by omega, le_refl _, fun hm => ?_⟩
      have := le_mx l _ hm; omega
    · have hm := cp_mem l hl
      exact ⟨hg, hg.2 _ hm, by have := le_mx l _ hm; omega, fun _ => rfl⟩

theorem cp_ne (l : List ℕ) (hl : l ≠ []) : cp l ≠ mx l + 1 := by
  have := le_mx l _ (cp_mem l hl); omega


/-- the two one-step extensions -/
def ext (l : List ℕ) : Finset (List ℕ) := {l ++ [mx l + 1], l ++ [cp l]}

/-- good lists of length n -/
def SS : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => {[1]}
  | n + 2 => (SS (n + 1)).biUnion ext

theorem Gd_single (x : ℕ) : Gd [x] ↔ x = 1 := by
  have := Gd_append [] x
  simp only [List.nil_append] at this
  rw [this, mx_nil]
  have : Gd [] := ⟨isFI_nil, by simp⟩
  simp [this]
  omega

theorem mem_SS (n : ℕ) (l : List ℕ) : l ∈ SS n ↔ l.length = n ∧ Gd l := by
  induction n generalizing l with
  | zero =>
    simp only [SS, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, isFI_nil, by simp⟩
    · exact fun h => h.1
  | succ n ih =>
    rcases n with _ | n
    · simp only [SS, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, (Gd_single 1).mpr rfl⟩
      · rintro ⟨hl, hg⟩
        rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
        · simp at hl
        · rw [(Gd_single x).mp hg]
        · simp at hl
    · simp only [SS, Finset.mem_biUnion, ext, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨l0, hl0, h⟩
        rw [ih] at hl0
        have hne : l0 ≠ [] := by rintro rfl; simp at hl0
        rcases h with rfl | rfl
        · refine ⟨by simp [hl0.1], (Gd_append_iff l0 hne hl0.2 _).mpr (Or.inl rfl)⟩
        · refine ⟨by simp [hl0.1], (Gd_append_iff l0 hne hl0.2 _).mpr (Or.inr rfl)⟩
      · rintro ⟨hl, hg⟩
        obtain ⟨l0, x, rfl⟩ : ∃ l0 x, l = l0 ++ [x] := by
          rcases List.eq_nil_or_concat l with h | ⟨L, b, h⟩
          · subst h; simp at hl
          · exact ⟨L, b, by rw [h, List.concat_eq_append]⟩
        have hg0 : Gd l0 := ((Gd_append l0 x).mp hg).1
        have hlen : l0.length = n + 1 := by simp at hl; omega
        have hne : l0 ≠ [] := by rintro rfl; simp at hlen
        refine ⟨l0, (ih l0).mpr ⟨hlen, hg0⟩, ?_⟩
        rcases (Gd_append_iff l0 hne hg0 x).mp hg with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl

theorem SS_ne_nil {n : ℕ} (hn : 1 ≤ n) {l : List ℕ} (hl : l ∈ SS n) : l ≠ [] := by
  rw [mem_SS] at hl; rintro rfl; simp at hl; omega

theorem card_filter_SS_succ (m : ℕ) (hm : 1 ≤ m) (Q : List ℕ → Prop) [DecidablePred Q] :
    ((SS (m + 1)).filter Q).card =
      ∑ l ∈ SS m, ((if Q (l ++ [mx l + 1]) then 1 else 0) + (if Q (l ++ [cp l]) then 1 else 0)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  show ((SS (k + 1)).biUnion ext |>.filter Q).card = _
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro l hl
    have hne := SS_ne_nil (by omega) hl
    have hd : l ++ [mx l + 1] ≠ l ++ [cp l] := by
      intro h; exact cp_ne l hne (by simpa using h.symm)
    unfold ext
    rw [Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp [hd]
  · intro a _ b _ hab
    simp only [Function.onFun]
    apply Finset.disjoint_filter_filter
    rw [Finset.disjoint_left]
    intro x hxa hxb
    apply hab
    unfold ext at hxa hxb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb
    have ha : x.dropLast = a := by rcases hxa with rfl | rfl <;> simp
    have hb : x.dropLast = b := by rcases hxb with rfl | rfl <;> simp
    rw [← ha, ← hb]


theorem trim_new (l : List ℕ) : trim (l ++ [mx l + 1]) = trim l := by
  rw [trim_append, if_neg]
  intro h; have := le_mx l _ h; omega

theorem trim_cp (l : List ℕ) (hl : l ≠ []) : trim (l ++ [cp l]) = trim l ++ [cp l] := by
  rw [trim_append, if_pos (cp_mem l hl)]

theorem trim_len_mono (p l : List ℕ) (h : p <+: l) : (trim p).length ≤ (trim l).length := by
  obtain ⟨r, rfl⟩ := h
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r x ih =>
    rw [← List.append_assoc, trim_append]
    split_ifs
    · rw [List.length_append]; omega
    · exact ih

theorem ext_count (t : ℕ) (ht : 1 ≤ t) (p : List ℕ) (hp : p ∈ SS t) :
    ∀ m, t ≤ m → ∀ j, ((SS m).filter
      (fun l => p <+: l ∧ (trim l).length = (trim p).length + j)).card = (m - t).choose j := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro j
    have hpl := ((mem_SS t p).mp hp).1
    rw [Nat.sub_self]
    rcases j with _ | j
    · rw [Nat.choose_zero_right, Finset.card_eq_one]
      refine ⟨p, ?_⟩
      ext l
      simp only [Finset.mem_filter, Finset.mem_singleton, add_zero]
      constructor
      · rintro ⟨hl, hpre, _⟩
        have := ((mem_SS t l).mp hl).1
        exact (hpre.eq_of_length (by omega)).symm
      · rintro rfl; exact ⟨hp, List.prefix_refl _, rfl⟩
    · rw [Nat.choose_zero_succ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l hl ⟨hpre, hlen⟩
      have := ((mem_SS t l).mp hl).1
      have := hpre.eq_of_length (by omega)
      subst this; omega
  | succ m hm ih =>
    intro j
    rw [card_filter_SS_succ m (by omega)]
    have hpl := ((mem_SS t p).mp hp).1
    have key : ∀ l ∈ SS m, ((if (p <+: l ++ [mx l + 1] ∧
        (trim (l ++ [mx l + 1])).length = (trim p).length + j) then 1 else 0) +
        (if (p <+: l ++ [cp l] ∧ (trim (l ++ [cp l])).length = (trim p).length + j)
          then 1 else 0)) =
        (if (p <+: l ∧ (trim l).length = (trim p).length + j) then 1 else 0) +
        (if (p <+: l ∧ (trim l).length + 1 = (trim p).length + j) then 1 else 0) := by
      intro l hl
      have hll := ((mem_SS m l).mp hl).1
      have hne := SS_ne_nil (by omega) hl
      have h1 := prefix_snoc_iff' p l (mx l + 1) (by omega)
      have h2 := prefix_snoc_iff' p l (cp l) (by omega)
      simp only [trim_new, trim_cp l hne, h1, h2, List.length_append, List.length_singleton]
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.card_filter,
      ← Finset.card_filter, ih j]
    rcases j with _ | j
    · rw [Finset.card_eq_zero.mpr]
      · simp
      · rw [Finset.filter_eq_empty_iff]
        rintro l _ ⟨hpre, hlen⟩
        have := trim_len_mono p l hpre; omega
    · have e : ((SS m).filter fun l => p <+: l ∧ (trim l).length + 1 = (trim p).length + (j + 1)) =
          (SS m).filter fun l => p <+: l ∧ (trim l).length = (trim p).length + j := by
        apply Finset.filter_congr; intro l _; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
      rw [e, ih j, show m + 1 - t = (m - t) + 1 by omega, Nat.choose_succ_succ]
      ring


theorem Gd_of_append (l r : List ℕ) (h : Gd (l ++ r)) : Gd l := by
  induction r using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton r x ih =>
    rw [← List.append_assoc] at h
    exact ih ((Gd_append _ x).mp h).1

theorem take_mem_SS {m : ℕ} {l : List ℕ} (hl : l ∈ SS m) (k : ℕ) (hk : k ≤ m) :
    l.take k ∈ SS k := by
  rw [mem_SS] at hl ⊢
  refine ⟨by simp; omega, Gd_of_append _ (l.drop k) ?_⟩
  rw [List.take_append_drop]; exact hl.2

/-- A(n,t) -/
def A (n t : ℕ) : ℕ := ((SS n).filter (fun l => l.getLastD 0 = 1 ∧ (trim l).length = t)).card

theorem mx_pos (l : List ℕ) (hl : l ≠ []) (hg : Gd l) : 1 ≤ mx l := by
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil l hl
  exact le_trans (hg.2 y hy) (le_mx l y hy)

theorem A_succ (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    A (m + 1) (t + 1) = ((SS m).filter (fun l => cp l = 1 ∧ (trim l).length = t)).card := by
  unfold A
  rw [card_filter_SS_succ m hm, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro l hl
  have hne := SS_ne_nil hm hl
  have hpos := mx_pos l hne ((mem_SS m l).mp hl).2
  rw [trim_new, trim_cp l hne]
  have e1 : (l ++ [mx l + 1]).getLastD 0 = mx l + 1 := by simp
  have e2 : (l ++ [cp l]).getLastD 0 = cp l := by simp
  rw [e1, e2, if_neg (by omega)]
  simp

theorem A_succ_zero (m : ℕ) (hm : 1 ≤ m) : A (m + 1) 0 = 0 := by
  unfold A
  rw [card_filter_SS_succ m hm]
  apply Finset.sum_eq_zero
  intro l hl
  have hne := SS_ne_nil hm hl
  have hpos := mx_pos l hne ((mem_SS m l).mp hl).2
  rw [trim_new, trim_cp l hne]
  have e1 : (l ++ [mx l + 1]).getLastD 0 = mx l + 1 := by simp
  rw [e1, if_neg (by omega), if_neg (by simp)]
  simp

theorem getLastD_snoc' (a : List ℕ) (x : ℕ) : (a ++ [x]).getLastD 0 = x := by simp

theorem cp_eq_last_take (l : List ℕ) (t : ℕ) (ht : (trim l).length = t) (hlt : t < l.length) :
    cp l = (l.take (t + 1)).getLastD 0 := by
  unfold cp
  have e : l.take (t + 1) = l.take t ++ [l[t]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]; simp
  rw [ht, e, getLastD_snoc']
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

theorem A_rec (m : ℕ) (hm : 1 ≤ m) (t : ℕ) (ht : t + 1 ≤ m) :
    A (m + 1) (t + 1) = ∑ c ∈ Finset.range (t + 1), A (t + 1) c * (m - (t + 1)).choose (t - c) := by
  rw [A_succ m hm]
  set B := (SS (t + 1)).filter (fun p => p.getLastD 0 = 1) with hB
  rw [Finset.card_eq_sum_card_fiberwise (f := fun l => l.take (t + 1)) (t := B)]
  · have hfib : ∀ p ∈ B, ((SS m).filter (fun l => cp l = 1 ∧ (trim l).length = t) |>.filter
        (fun l => l.take (t + 1) = p)).card = (m - (t + 1)).choose (t - (trim p).length) := by
      intro p hp
      rw [hB, Finset.mem_filter] at hp
      have hpl := ((mem_SS _ p).mp hp.1).1
      have hlt := length_trim_lt p (SS_ne_nil (by omega) hp.1)
      rw [← ext_count (t + 1) (by omega) p hp.1 m ht (t - (trim p).length)]
      congr 1
      ext l
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hl, h1, h2⟩, h3⟩
        refine ⟨hl, ?_, by omega⟩
        rw [← h3]; exact List.take_prefix _ _
      · rintro ⟨hl, h1, h2⟩
        have hll := ((mem_SS m l).mp hl).1
        have h3 : l.take (t + 1) = p := by
          rw [List.prefix_iff_eq_take] at h1; rw [h1, hpl]
        have h2' : (trim l).length = t := by omega
        refine ⟨⟨hl, ?_, h2'⟩, h3⟩
        rw [cp_eq_last_take l t h2' (by omega), h3]; exact hp.2
    rw [Finset.sum_congr rfl hfib]
    unfold A
    have hmaps : ∀ p ∈ B, (trim p).length ∈ Finset.range (t + 1) := by
      intro p hp
      rw [hB, Finset.mem_filter] at hp
      have hpl := ((mem_SS _ p).mp hp.1).1
      have := length_trim_lt p (SS_ne_nil (by omega) hp.1)
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
      Finset.sum_const, smul_eq_mul, hB, Finset.filter_filter]
  · intro l hl0
    have hl := Finset.mem_filter.mp hl0
    have hll := ((mem_SS m l).mp hl.1).1
    have hlt := length_trim_lt l (SS_ne_nil hm hl.1)
    rw [Finset.mem_coe, hB, Finset.mem_filter]
    refine ⟨take_mem_SS hl.1 _ (by omega), ?_⟩
    rw [← cp_eq_last_take l t hl.2.2 (by omega)]; exact hl.2.1


theorem T_eq (n : ℕ) : T n 1 = ((SS n).filter (fun l => l.getLastD 0 = 1)).card := by
  unfold T
  apply Finset.card_bij (fun v _ => List.ofFn v)
  · intro v hv
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hv ⊢
    refine ⟨(mem_SS n _).mpr ⟨List.length_ofFn, hv.2.1, ?_⟩, hv.2.2⟩
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact (hv.1 i).1
  · intro a _ b _ h
    exact List.ofFn_injective h
  · intro l hl
    simp only [Finset.mem_filter] at hl
    obtain ⟨hlen, hg⟩ := (mem_SS n l).mp hl.1
    subst hlen
    refine ⟨fun i => l[i], ?_, List.ofFn_getElem⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, List.ofFn_getElem]
    have e : (List.ofFn fun i : Fin l.length => l[i]) = l := List.ofFn_getElem
    rw [e]
    refine ⟨fun i => ⟨hg.2 _ (List.getElem_mem _), ?_⟩, hg.1, hl.2⟩
    exact le_trans (le_mx l _ (List.getElem_mem _)) (Gd_mx_le l hg)

theorem T_eq_sum (n : ℕ) (hn : 1 ≤ n) : T n 1 = ∑ t ∈ Finset.range n, A n t := by
  rw [T_eq]
  unfold A
  rw [Finset.card_eq_sum_card_fiberwise (f := fun l => (trim l).length) (t := Finset.range n)]
  · apply Finset.sum_congr rfl
    intro t _
    rw [Finset.filter_filter]
  · intro l hl
    have h := (Finset.mem_filter.mp hl).1
    have hll := ((mem_SS n l).mp h).1
    have := length_trim_lt l (SS_ne_nil hn h)
    rw [Finset.mem_coe, Finset.mem_range]; simp only; omega


/-- compositions of M into exactly s parts, each in [1, r] -/
def P : ℕ → ℕ → ℕ → ℕ
  | M, 0, _ => if M = 0 then 1 else 0
  | M, s + 1, r => ∑ j ∈ Finset.range r, if j + 1 ≤ M then P (M - (j + 1)) s r else 0

theorem P_zero (M r : ℕ) : P M 0 r = if M = 0 then 1 else 0 := by simp [P]

theorem P_succ (M s r : ℕ) :
    P M (s + 1) r = ∑ j ∈ Finset.range r, if j + 1 ≤ M then P (M - (j + 1)) s r else 0 := by
  simp [P]

theorem P_lt (s : ℕ) : ∀ M r, M < s → P M s r = 0 := by
  induction s with
  | zero => intro M r h; omega
  | succ s ih =>
    intro M r h
    rw [P_succ]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with h1
    · exact ih _ _ (by omega)
    · rfl

/-- right side of the part-lowering identity -/
def R (M s r : ℕ) : ℕ :=
  if s ≤ M then ∑ u ∈ Finset.range (s + 1), s.choose u * P (M - s) u r else 0

theorem pascal_sum (f : ℕ → ℕ) (s : ℕ) :
    ∑ u ∈ Finset.range (s + 2), (s + 1).choose u * f u =
      ∑ u ∈ Finset.range (s + 1), s.choose u * f u +
        ∑ u ∈ Finset.range (s + 1), s.choose u * f (u + 1) := by
  rw [Finset.sum_range_succ' (fun u => (s + 1).choose u * f u)]
  have h1 : ∀ u ∈ Finset.range (s + 1), (s + 1).choose (u + 1) * f (u + 1) =
      s.choose u * f (u + 1) + s.choose (u + 1) * f (u + 1) := by
    intro u _; rw [Nat.choose_succ_succ]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : ∑ u ∈ Finset.range (s + 1), s.choose u * f u =
      ∑ u ∈ Finset.range (s + 1), s.choose (u + 1) * f (u + 1) + (s + 1).choose 0 * f 0 := by
    rw [Finset.sum_range_succ' (fun u => s.choose u * f u), Finset.sum_range_succ,
      Nat.choose_succ_self]
    simp
  rw [h2]; ring

theorem R_eq (M s r : ℕ) (h : s ≤ M) :
    R M s r = ∑ u ∈ Finset.range (s + 1), s.choose u * P (M - s) u r := by
  simp [R, h]

theorem P_lower (s : ℕ) : ∀ M r, P M s (r + 1) = R M s r := by
  induction s with
  | zero =>
    intro M r
    simp [R, P_zero]
  | succ s ih =>
    intro M r
    rw [P_succ, Finset.sum_range_succ']
    simp only [ih]
    by_cases hM : s + 1 ≤ M
    · rw [R_eq M (s + 1) r hM, pascal_sum, R_eq (M - (0 + 1)) s r (by omega), if_pos (by omega),
        show M - (0 + 1) - s = M - (s + 1) by omega, add_comm]
      congr 1
      have hc : ∀ u ∈ Finset.range (s + 1), s.choose u * P (M - (s + 1)) (u + 1) r =
          ∑ i ∈ Finset.range r, s.choose u *
            (if i + 1 ≤ M - (s + 1) then P (M - (s + 1) - (i + 1)) u r else 0) := by
        intro u _; rw [P_succ, Finset.mul_sum]
      rw [Finset.sum_congr rfl hc, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i + 1 + 1 + s ≤ M
      · rw [if_pos (by omega), R_eq _ s r (by omega)]
        apply Finset.sum_congr rfl
        intro u _
        rw [if_pos (by omega), show M - (i + 1 + 1) - s = M - (s + 1) - (i + 1) by omega]
      · rw [Finset.sum_eq_zero]
        · split_ifs with h1
          · simp [R, show ¬ s ≤ M - (i + 1 + 1) by omega]
          · rfl
        · intro u _; rw [if_neg (by omega), mul_zero]
    · rw [show R M (s + 1) r = 0 by simp [R]; omega]
      have hz : ∀ K, K + 1 ≤ M → R (M - (K + 1)) s r = 0 := by
        intro K hK; simp only [R]; rw [if_neg (by omega)]
      rw [Finset.sum_eq_zero (fun i _ => by split_ifs with h <;> [exact hz _ h; rfl])]
      split_ifs with h
      · simp [hz 0 h]
      · rfl


theorem P_r0 (M s : ℕ) (h : 1 ≤ M) : P M s 0 = 0 := by
  rcases s with _ | s
  · rw [P_zero, if_neg (by omega)]
  · rw [P_succ]; simp

theorem A_one : A 1 0 = 1 := by
  decide

theorem sum_range_ext (f : ℕ → ℕ) (K N : ℕ) (hN : K ≤ N) (hf : ∀ u, K ≤ u → u < N → f u = 0) :
    ∑ u ∈ Finset.range N, f u = ∑ u ∈ Finset.range K, f u := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
  intro u hu hu'
  simp only [Finset.mem_range] at hu hu'
  exact hf u (by omega) hu

theorem A_formula : ∀ n, 1 ≤ n → ∀ t, t < n →
    A n t = ∑ r ∈ Finset.range n, P (n - 1 - r) (n - 1 - t) r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn t ht
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    obtain rfl : t = 0 := by omega
    rw [A_one]; simp [P_zero]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rcases t with _ | t
  · rw [A_succ_zero m hm]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    rcases r with _ | r
    · exact P_r0 _ _ (by omega)
    · exact P_lt _ _ _ (by omega)
  · have htm : t + 1 ≤ m := by omega
    rw [A_rec m hm t htm]
    simp only [show m + 1 - 1 = m by omega]
    rw [Finset.sum_range_succ' (fun x => P (m - x) (m - (t + 1)) x), Nat.sub_zero, P_r0 _ _ hm, add_zero]
    set S := m - (t + 1) with hS
    -- LHS rewrite with IH
    have hL : ∀ c ∈ Finset.range (t + 1), A (t + 1) c * S.choose (t - c) =
        ∑ r ∈ Finset.range (t + 1), S.choose (t - c) * P (t - r) (t - c) r := by
      intro c hc
      rw [Finset.mem_range] at hc
      rw [ih (t + 1) (by omega) (by omega) c hc, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [show t + 1 - 1 - r = t - r by omega, show t + 1 - 1 - c = t - c by omega]; ring
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    rw [sum_range_ext _ (t + 1) m htm]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [P_lower, R_eq _ _ _ (by omega), show m - (r + 1) - S = t - r by omega]
      rw [← Finset.sum_range_reflect]
      have e1 : ∀ c ∈ Finset.range (t + 1), S.choose (t - (t + 1 - 1 - c)) * P (t - r) (t - (t + 1 - 1 - c)) r
          = S.choose c * P (t - r) c r := by
        intro c hc; rw [Finset.mem_range] at hc; rw [show t - (t + 1 - 1 - c) = c by omega]
      rw [Finset.sum_congr rfl e1]
      rw [← sum_range_ext (fun c => S.choose c * P (t - r) c r) (t + 1) (t + 1 + S + 1) (by omega),
        ← sum_range_ext (fun c => S.choose c * P (t - r) c r) (S + 1) (t + 1 + S + 1) (by omega)]
      · intro u hu _
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      · intro u hu _
        rw [P_lt _ _ _ (by omega), mul_zero]
    · intro r hr hr'
      rw [P_lower]
      simp only [R]
      rw [if_neg (by omega)]


/-- lists of length s, entries in [1,r], summing to M -/
def LS : ℕ → ℕ → ℕ → Finset (List ℕ)
  | M, 0, _ => if M = 0 then {[]} else ∅
  | M, s + 1, r => (Finset.range r).biUnion fun j =>
      if j + 1 ≤ M then (LS (M - (j + 1)) s r).image (List.cons (j + 1)) else ∅

theorem mem_LS (s : ℕ) : ∀ M r l, l ∈ LS M s r ↔
    l.length = s ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ r) ∧ l.sum = M := by
  induction s with
  | zero =>
    intro M r l
    simp only [LS]
    split_ifs with h
    · subst h; simp [List.length_eq_zero_iff]
      intro h; subst h; simp
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hl, _, hs⟩
      rw [List.length_eq_zero_iff] at hl; subst hl; simp at hs; omega
  | succ s ih =>
    intro M r l
    simp only [LS, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, hmem⟩
      split_ifs at hmem with h
      · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hmem
        rw [ih] at hl'
        refine ⟨by simp [hl'.1], ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact hl'.2.1 x hx
        · simp [hl'.2.2]; omega
      · simp at hmem
    · rintro ⟨hl, hb, hs⟩
      rcases l with _ | ⟨a, l'⟩
      · simp at hl
      · have ha := hb a (by simp)
        refine ⟨a - 1, by omega, ?_⟩
        simp at hs
        rw [if_pos (by omega)]
        apply Finset.mem_image.mpr
        refine ⟨l', (ih _ _ _).mpr ⟨by simpa using hl, fun x hx => hb x (by simp [hx]), by omega⟩, ?_⟩
        congr 1; omega

theorem card_LS (s : ℕ) : ∀ M r, (LS M s r).card = P M s r := by
  induction s with
  | zero => intro M r; simp only [LS, P_zero]; split_ifs <;> simp
  | succ s ih =>
    intro M r
    rw [LS, P_succ, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      split_ifs with h
      · rw [Finset.card_image_of_injective _ (List.cons_injective), ih]
      · rfl
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxa hxb
      split_ifs at hxa hxb
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxa
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hxb
        simp at h; omega
      all_goals simp at hxa hxb


/-- the target list set for compositions with largest first part -/
def U (n : ℕ) : Finset (List ℕ) :=
  (Finset.range n).biUnion fun r => (Finset.range n).biUnion fun s =>
    (LS (n - 1 - r) s r).image (List.cons (r + 1))

theorem card_U (n : ℕ) :
    (U n).card = ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n, P (n - 1 - r) s r := by
  unfold U
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro s _
      rw [Finset.card_image_of_injective _ (List.cons_injective), card_LS]
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxa hxb
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxa
      obtain ⟨z, hz, h⟩ := Finset.mem_image.mp hxb
      have h1 := ((mem_LS _ _ _ _).mp hy).1
      have h2 := ((mem_LS _ _ _ _).mp hz).1
      simp only [List.cons.injEq, true_and] at h
      subst h; exact hab (h1.symm.trans h2)
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_biUnion, Finset.mem_image] at hxa hxb
    obtain ⟨_, _, y, _, rfl⟩ := hxa
    obtain ⟨_, _, z, _, h⟩ := hxb
    simp only [List.cons.injEq] at h
    exact hab (by omega)

theorem b_eq (n : ℕ) (hn : 1 ≤ n) : b n = (U n).card := by
  unfold b
  apply Finset.card_bij (fun c _ => c.blocks)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨a, rest, hab⟩ : ∃ a rest, c.blocks = a :: rest := by
      rcases h : c.blocks with _ | ⟨a, rest⟩
      · exact absurd ((Composition.blocks_eq_nil c).mp h) (by omega)
      · exact ⟨a, rest, rfl⟩
    rw [hab] at hc ⊢
    simp only [List.tail_cons, List.headI_cons] at hc
    have ha1 : 1 ≤ a := c.one_le_blocks (by rw [hab]; simp)
    have hsum : a + rest.sum = n := by have := c.blocks_sum; rw [hab] at this; simpa using this
    have hpos : ∀ x ∈ rest, 1 ≤ x := fun x hx => c.one_le_blocks (by rw [hab]; simp [hx])
    have hlen := List.length_le_sum_of_one_le rest hpos
    unfold U
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    refine ⟨a - 1, by omega, rest.length, by omega, rest, ?_, by congr 1; omega⟩
    rw [mem_LS]
    refine ⟨rfl, fun x hx => ⟨hpos x hx, by have := hc x hx; omega⟩, by omega⟩
  · intro c₁ _ c₂ _ h
    exact Composition.ext h
  · intro l hl
    unfold U at hl
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hl
    obtain ⟨r, hr, s, hs, rest, hrest, rfl⟩ := hl
    rw [mem_LS] at hrest
    refine ⟨⟨(r + 1) :: rest, ?_, ?_⟩, ?_, rfl⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · have := (hrest.2.1 i hi).1; omega
    · simp [hrest.2.2]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.tail_cons, List.headI_cons]
      intro x hx; have := (hrest.2.1 x hx).2; omega

theorem final (n : ℕ) (hn : 1 ≤ n) : T n 1 = b n := by
  rw [T_eq_sum n hn, b_eq n hn, card_U]
  rw [Finset.sum_congr rfl (fun t ht => A_formula n hn t (Finset.mem_range.mp ht)), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  rw [show n - 1 - (n - 1 - s) = s by omega]

end OMA.S_oeis_a120643.Aux

open OMA.S_oeis_a120643 in
theorem OMA.solution : type_of% @OMA.S_oeis_a120643.main := by
  intro n hn
  exact OMA.S_oeis_a120643.Aux.final n hn
