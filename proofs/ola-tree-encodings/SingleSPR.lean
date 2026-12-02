/-
  SingleSPR.lean — Sharp deterministic single-rSPR upper bound
  `d_OLA(T, T') ≤ min(n - 2, 2 * ht(T) - 2)` and resolution of Conjecture 5 of
  Richman, Zhang, and Matsen IV (2026).

  Co-authors and owners: Cole Dexter and Gemini 4 Neon.
-/

import Basic

namespace OLA

/-! ### 1. Well-Labeled Phylogenetic Trees & Universal `m = 1` Invariant -/

/-- A rooted binary tree `T` is canonically leaf-labeled on `{0, ..., n - 1}` (`n ≥ 2`). -/
structure WellLabeled (T : BTree) (n : Nat) : Prop where
  hn : 2 ≤ n
  nodup : Nodup T.leaves
  count : T.leafCount = n
  mem_of_lt : ∀ x, x < n → x ∈ T.leaves
  lt_of_mem : ∀ x, x ∈ T.leaves → x < n

theorem restrict_le_none_of_all_gt {T : BTree} {m : Nat}
    (h : ∀ x ∈ T.leaves, m < x) :
    T.restrict (fun x => decide (x ≤ m)) = none := by
  induction T with
  | leaf x =>
    have hx : ¬ x ≤ m := by
      have := h x (by simp [BTree.leaves])
      omega
    simp [BTree.restrict, hx]
  | node l r ihl ihr =>
    have hl := ihl (fun x hx => h x (List.mem_append_left _ hx))
    have hr := ihr (fun x hx => h x (List.mem_append_right _ hx))
    simp [BTree.restrict, hl, hr]

theorem restrict_congr_on_leaves {p q : Nat → Bool} {T : BTree}
    (h : ∀ x ∈ T.leaves, p x = q x) : T.restrict p = T.restrict q := by
  induction T with
  | leaf x =>
    simp only [BTree.restrict, h x (by simp [BTree.leaves])]
  | node l r ihl ihr =>
    simp only [BTree.restrict,
               ihl (fun x hx => h x (List.mem_append_left _ hx)),
               ihr (fun x hx => h x (List.mem_append_right _ hx))]

theorem restrict_one_of_zero_not_one {T : BTree} (hn : Nodup T.leaves)
    (h0 : 0 ∈ T.leaves) (h1 : 1 ∉ T.leaves) :
    T.restrict (fun x => decide (x ≤ 1)) = some (.leaf 0) := by
  have hcongr : T.restrict (fun x => decide (x ≤ 1)) =
      T.restrict (fun x => decide (x ≤ 0)) := by
    apply restrict_congr_on_leaves
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; rfl
    · have hxne1 : x ≠ 1 := fun heq => h1 (heq ▸ hx)
      have hgt1 : ¬ x ≤ 1 := by omega
      have hgt0 : ¬ x ≤ 0 := by omega
      simp [hgt1, hgt0]
  rw [hcongr]
  have hcf0 : T.cf = 0 := by
    have := cf_le_of_mem_leaves h0
    omega
  exact restrict_le_cf_eq_leaf hn hcf0

theorem restrict_one_of_one_not_zero {T : BTree} (hn : Nodup T.leaves)
    (h0 : 0 ∉ T.leaves) (h1 : 1 ∈ T.leaves) :
    T.restrict (fun x => decide (x ≤ 1)) = some (.leaf 1) := by
  have hcf1 : T.cf = 1 := by
    have hle := cf_le_of_mem_leaves h1
    have hmem := cf_mem_leaves T
    have hne0 : T.cf ≠ 0 := fun heq => h0 (heq ▸ hmem)
    omega
  exact restrict_le_cf_eq_leaf hn hcf1

theorem restrict_one_cherry {T : BTree} (hn : Nodup T.leaves)
    (h0 : 0 ∈ T.leaves) (h1 : 1 ∈ T.leaves) :
    T.restrict (fun x => decide (x ≤ 1)) = some (.node (.leaf 0) (.leaf 1)) ∨
    T.restrict (fun x => decide (x ≤ 1)) = some (.node (.leaf 1) (.leaf 0)) := by
  induction T with
  | leaf x =>
    simp only [BTree.leaves, List.mem_singleton] at h0 h1
    omega
  | node l r ihl ihr =>
    have hnl := nodup_append_left hn
    have hnr := nodup_append_right hn
    simp only [BTree.leaves, List.mem_append] at h0 h1
    cases h0 with
    | inl h0l =>
      have h0_not_r : 0 ∉ r.leaves := fun h0r => nodup_disjoint hn h0l h0r
      cases h1 with
      | inl h1l =>
        have h1_not_r : 1 ∉ r.leaves := fun h1r => nodup_disjoint hn h1l h1r
        have hr_none : r.restrict (fun x => decide (x ≤ 1)) = none := by
          apply restrict_le_none_of_all_gt
          intro x hx
          have ne0 : x ≠ 0 := fun e => h0_not_r (e ▸ hx)
          have ne1 : x ≠ 1 := fun e => h1_not_r (e ▸ hx)
          omega
        simp only [BTree.restrict, hr_none]
        cases hl : l.restrict (fun x => decide (x ≤ 1)) with
        | none =>
          cases ihl hnl h0l h1l with
          | inl h => rw [hl] at h; cases h
          | inr h => rw [hl] at h; cases h
        | some lm =>
          have hih := ihl hnl h0l h1l
          rw [hl] at hih
          exact hih
      | inr h1r =>
        have h1_not_l : 1 ∉ l.leaves := fun h1l => nodup_disjoint hn h1l h1r
        have hl_res := restrict_one_of_zero_not_one hnl h0l h1_not_l
        have hr_res := restrict_one_of_one_not_zero hnr h0_not_r h1r
        exact Or.inl (by simp [BTree.restrict, hl_res, hr_res])
    | inr h0r =>
      have h0_not_l : 0 ∉ l.leaves := fun h0l => nodup_disjoint hn h0l h0r
      cases h1 with
      | inl h1l =>
        have h1_not_r : 1 ∉ r.leaves := fun h1r => nodup_disjoint hn h1l h1r
        have hl_res := restrict_one_of_one_not_zero hnl h0_not_l h1l
        have hr_res := restrict_one_of_zero_not_one hnr h0r h1_not_r
        exact Or.inr (by simp [BTree.restrict, hl_res, hr_res])
      | inr h1r =>
        have h1_not_l : 1 ∉ l.leaves := fun h1l => nodup_disjoint hn h1l h1r
        have hl_none : l.restrict (fun x => decide (x ≤ 1)) = none := by
          apply restrict_le_none_of_all_gt
          intro x hx
          have ne0 : x ≠ 0 := fun e => h0_not_l (e ▸ hx)
          have ne1 : x ≠ 1 := fun e => h1_not_l (e ▸ hx)
          omega
        simp only [BTree.restrict, hl_none]
        cases hr : r.restrict (fun x => decide (x ≤ 1)) with
        | none =>
          cases ihr hnr h0r h1r with
          | inl h => rw [hr] at h; cases h
          | inr h => rw [hr] at h; cases h
        | some rm =>
          have hih := ihr hnr h0r h1r
          rw [hr] at hih
          exact hih

/-- **Universal First-Entry Invariant:** In any duplicate-free tree containing leaves `0`
    and `1`, the first OLA entry `olaEntry T 1` is identically `0`. -/
theorem olaEntry_one_eq_zero {T : BTree} (hn : Nodup T.leaves)
    (h0 : 0 ∈ T.leaves) (h1 : 1 ∈ T.leaves) : olaEntry T 1 = 0 := by
  cases restrict_one_cherry hn h0 h1 with
  | inl h => simp [olaEntry, h, BTree.annotate, LTNode.siblingLabel, LTNode.label]
  | inr h => simp [olaEntry, h, BTree.annotate, LTNode.siblingLabel, LTNode.label]

/-! ### 2. Clade-Splitter Bijectivity & Mismatch Pigeonhole Lemmas -/

theorem splitters_subset_leaves (T : BTree) : ∀ k ∈ T.splitters, k ∈ T.leaves := by
  induction T with
  | leaf _ => intro _ hk; cases hk
  | node l r ihl ihr =>
    intro k hk
    simp only [BTree.splitters, List.mem_cons, List.mem_append] at hk
    simp only [BTree.leaves, List.mem_append]
    rcases hk with rfl | hkl | hkr
    · by_cases hle : l.cf ≤ r.cf
      · have hm : max l.cf r.cf = r.cf := by omega
        rw [hm]; exact Or.inr (cf_mem_leaves r)
      · have hm : max l.cf r.cf = l.cf := by omega
        rw [hm]; exact Or.inl (cf_mem_leaves l)
    · exact Or.inl (ihl k hkl)
    · exact Or.inr (ihr k hkr)

theorem cf_lt_of_mem_splitters {T : BTree} (hn : Nodup T.leaves) :
    ∀ k ∈ T.splitters, T.cf < k := by
  induction T with
  | leaf _ => intro _ hk; cases hk
  | node l r ihl ihr =>
    have hnl := nodup_append_left hn
    have hnr := nodup_append_right hn
    have hneq : l.cf ≠ r.cf := fun heq =>
      nodup_disjoint hn (cf_mem_leaves l) (heq ▸ cf_mem_leaves r)
    intro k hk
    simp only [BTree.splitters, List.mem_cons, List.mem_append] at hk
    simp only [BTree.cf]
    rcases hk with rfl | hkl | hkr
    · omega
    · have := ihl hnl k hkl; omega
    · have := ihr hnr k hkr; omega

theorem nodup_append_disj {α : Type} {l1 l2 : List α}
    (h1 : Nodup l1) (h2 : Nodup l2) (hd : ∀ x ∈ l1, x ∉ l2) : Nodup (l1 ++ l2) := by
  induction h1 with
  | nil => exact h2
  | @cons y ys hy_not _ ih =>
    refine Nodup.cons ?_ (ih (fun z hz => hd z (List.mem_cons_of_mem y hz)))
    intro hy_app
    simp only [List.append_eq, List.mem_append] at hy_app
    cases hy_app with
    | inl h_in1 => exact hy_not h_in1
    | inr h_in2 => exact hd y (List.mem_cons_self ..) h_in2

theorem nodup_splitters {T : BTree} (hn : Nodup T.leaves) : Nodup T.splitters := by
  induction T with
  | leaf _ => exact Nodup.nil
  | node l r ihl ihr =>
    have hnl := nodup_append_left hn
    have hnr := nodup_append_right hn
    have hneq : l.cf ≠ r.cf := fun heq =>
      nodup_disjoint hn (cf_mem_leaves l) (heq ▸ cf_mem_leaves r)
    simp only [BTree.splitters]
    refine Nodup.cons ?_ (nodup_append_disj (ihl hnl) (ihr hnr) ?_)
    · intro hmem
      simp only [List.mem_append] at hmem
      by_cases hle : l.cf ≤ r.cf
      · have hm : max l.cf r.cf = r.cf := by omega
        rw [hm] at hmem
        cases hmem with
        | inl h_in_l =>
          exact nodup_disjoint hn (splitters_subset_leaves l r.cf h_in_l) (cf_mem_leaves r)
        | inr h_in_r =>
          have := cf_lt_of_mem_splitters hnr r.cf h_in_r
          omega
      · have hm : max l.cf r.cf = l.cf := by omega
        rw [hm] at hmem
        cases hmem with
        | inl h_in_l =>
          have := cf_lt_of_mem_splitters hnl l.cf h_in_l
          omega
        | inr h_in_r =>
          exact nodup_disjoint hn (cf_mem_leaves l) (splitters_subset_leaves r l.cf h_in_r)
    · intro x hxl hxr
      exact nodup_disjoint hn (splitters_subset_leaves l x hxl) (splitters_subset_leaves r x hxr)

/-- Erase first occurrence of `x` from a `List Nat`. -/
def eraseOne (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x == y then ys else y :: eraseOne x ys

theorem eraseOne_length_of_mem {x : Nat} {ys : List Nat} (h : x ∈ ys) :
    (eraseOne x ys).length + 1 = ys.length := by
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    simp only [eraseOne]
    by_cases hxy : x == y
    · simp [hxy]
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      simp only [List.mem_cons] at h
      cases h with
      | inl heq =>
        subst heq
        simp at hxy
      | inr hmem =>
        have := ih hmem
        omega

theorem mem_eraseOne_of_ne {x z : Nat} {ys : List Nat} (hz : z ∈ ys) (hne : z ≠ x) :
    z ∈ eraseOne x ys := by
  induction ys with
  | nil => cases hz
  | cons y ys ih =>
    simp only [eraseOne]
    by_cases hxy : x == y
    · have heq : x = y := of_decide_eq_true hxy
      subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      simp only [List.mem_cons] at hz
      cases hz with
      | inl hzx => exact False.elim (hne hzx)
      | inr hmem => exact hmem
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      simp only [List.mem_cons] at hz
      cases hz with
      | inl hzy => exact Or.inl hzy
      | inr hmem => exact Or.inr (ih hmem)

theorem mem_of_mem_eraseOne {x z : Nat} {ys : List Nat} (hz : z ∈ eraseOne x ys) :
    z ∈ ys := by
  induction ys with
  | nil => cases hz
  | cons y ys ih =>
    simp only [eraseOne] at hz
    by_cases hxy : x == y
    · simp only [hxy, ↓reduceIte] at hz
      exact List.mem_cons_of_mem y hz
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hz
      cases hz with
      | inl hzy => subst hzy; exact List.mem_cons_self ..
      | inr hmem => exact List.mem_cons_of_mem y (ih hmem)

theorem nodup_length_le_of_subset {A B : List Nat} (hn : Nodup A)
    (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction hn generalizing B with
  | nil => exact Nat.zero_le _
  | @cons a as ha_not _ ih =>
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hlen := eraseOne_length_of_mem haB
    have hsub' : ∀ x ∈ as, x ∈ eraseOne a B := by
      intro x hx
      have hxB := hsub x (List.mem_cons_of_mem a hx)
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
      exact mem_eraseOne_of_ne hxB hne
    have := ih hsub'
    simp only [List.length_cons]
    omega

theorem subset_of_nodup_subset_length_le {A B : List Nat} (hn : Nodup A)
    (hsub : ∀ x ∈ A, x ∈ B) (hlen : B.length ≤ A.length) :
    ∀ y ∈ B, y ∈ A := by
  induction hn generalizing B with
  | nil =>
    intro y hy
    cases B with
    | nil => cases hy
    | cons _ _ => simp at hlen
  | @cons a as ha_not _ ih =>
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have herase_len := eraseOne_length_of_mem haB
    have hsub' : ∀ x ∈ as, x ∈ eraseOne a B := by
      intro x hx
      exact mem_eraseOne_of_ne (hsub x (List.mem_cons_of_mem a hx))
        (fun heq => ha_not (heq ▸ hx))
    simp only [List.length_cons] at hlen
    have hcov := ih hsub' (by omega)
    intro y hy
    by_cases hya : y = a
    · subst hya; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a (hcov y (mem_eraseOne_of_ne hy hya))

theorem nodup_range_shift : ∀ (k shift : Nat),
    Nodup ((List.range k).map (fun i => i + shift))
  | 0, _ => Nodup.nil
  | k + 1, shift => by
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine nodup_append_disj (nodup_range_shift k shift) (Nodup.cons (by simp) Nodup.nil) ?_
    intro x hx hy
    rw [List.mem_map] at hx
    rw [List.mem_singleton] at hy
    rcases hx with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    omega

theorem mem_range_shift_iff {k i : Nat} :
    i ∈ (List.range k).map (fun j => j + 1) ↔ 1 ≤ i ∧ i ≤ k := by
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨i - 1, ?_, by omega⟩
    rw [List.mem_range]
    omega

/-- **Clade-Splitter Surjectivity:** In any `WellLabeled T n` tree, every rank `k` with
    `1 ≤ k < n` occurs as a clade-splitter in `T.splitters`. -/
theorem mem_splitters_of_wellLabeled {T : BTree} {n : Nat} (hw : WellLabeled T n) :
    ∀ k, 1 ≤ k → k < n → k ∈ T.splitters := by
  let target := (List.range (n - 1)).map (fun j => j + 1)
  have hsub : ∀ x ∈ T.splitters, x ∈ target := by
    intro x hx
    rw [mem_range_shift_iff]
    have hgt : T.cf < x := cf_lt_of_mem_splitters hw.nodup x hx
    have hlt : x < n := hw.lt_of_mem x (splitters_subset_leaves T x hx)
    omega
  have hlen_sp : T.splitters.length = n - 1 := by
    have := splitters_length T
    have := hw.count
    have := hw.hn
    omega
  have hlen_tg : target.length = n - 1 := by simp [target]
  have hcov := subset_of_nodup_subset_length_le (nodup_splitters hw.nodup) hsub (by omega)
  intro k hk1 hkn
  apply hcov k
  rw [mem_range_shift_iff]
  have := hw.hn
  omega

theorem nodup_filter {α : Type} (p : α → Bool) {xs : List α} (h : Nodup xs) :
    Nodup (xs.filter p) := by
  induction h with
  | nil => exact Nodup.nil
  | @cons x xs hx_not _ ih =>
    simp only [List.filter]
    cases hp : p x with
    | false => exact ih
    | true =>
      refine Nodup.cons ?_ ih
      intro hmem
      rw [List.mem_filter] at hmem
      exact hx_not hmem.1

theorem hammingDist_map_eq_filter_len (f g : Nat → Int) (xs : List Nat) :
    hammingDist (xs.map f) (xs.map g) = (xs.filter (fun x => f x != g x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, hammingDist, List.filter]
    by_cases h : f x = g x
    · simp [h, ih]
    · have hbeq : (f x == g x) = false := by
        cases heq : (f x == g x)
        · rfl
        · exact False.elim (h (of_decide_eq_true heq))
      have hbne : (f x != g x) = true := by
        simp [bne, hbeq]
      simp [hbeq, hbne, ih]
      omega

theorem filter_length_le (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.filter, List.length_cons]
    cases p x <;> simp <;> omega

theorem filter_length_lt_of_false {p : Nat → Bool} {xs : List Nat} {m0 : Nat}
    (hm : m0 ∈ xs) (hf : p m0 = false) :
    (xs.filter p).length + 1 ≤ xs.length := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.mem_cons] at hm
    simp only [List.filter, List.length_cons]
    cases hm with
    | inl heq =>
      subst heq
      simp only [hf]
      have := filter_length_le p xs
      omega
    | inr hmem =>
      have := ih hmem
      cases p x <;> simp <;> omega

/-- **Universal `n - 2` Upper Bound on `olaDist`:** For any two well-labeled trees `T, T'`
    on `{0, ..., n - 1}` (`n ≥ 2`), `olaDist T T' n ≤ n - 2`. -/
theorem olaDist_le_n_sub_two {T T' : BTree} {n : Nat}
    (hw : WellLabeled T n) (hw' : WellLabeled T' n) :
    olaDist T T' n ≤ n - 2 := by
  unfold olaDist olaVector
  rw [hammingDist_map_eq_filter_len]
  let idxs := (List.range (n - 1)).map (fun i => i + 1)
  have hmap_eq :
      ((List.range (n - 1)).filter (fun x => olaEntry T (x + 1) != olaEntry T' (x + 1))).length =
      (idxs.filter (fun m => olaEntry T m != olaEntry T' m)).length := by
    dsimp only [idxs]
    rw [List.filter_map, List.length_map]
    rfl
  rw [hmap_eq]
  have h1_mem : 1 ∈ idxs := by
    rw [mem_range_shift_iff]
    have := hw.hn; omega
  have h1_eq : (olaEntry T 1 != olaEntry T' 1) = false := by
    have e1 := olaEntry_one_eq_zero hw.nodup (hw.mem_of_lt 0 (by have := hw.hn; omega))
                 (hw.mem_of_lt 1 (by have := hw.hn; omega))
    have e2 := olaEntry_one_eq_zero hw'.nodup (hw'.mem_of_lt 0 (by have := hw'.hn; omega))
                 (hw'.mem_of_lt 1 (by have := hw'.hn; omega))
    simp [e1, e2]
  have hlt := filter_length_lt_of_false (p := fun m => olaEntry T m != olaEntry T' m) h1_mem h1_eq
  have hlen : idxs.length = n - 1 := by simp [idxs]
  omega

/-- **Clean/Dirty Splitter Reduction Lemma:** If `T.splitters` is covered by `Clean` and
    `Dirty` such that `olaEntry T m = olaEntry T' m` for all `m ∈ Clean`, then
    `olaDist T T' n ≤ Dirty.length`, and if some `m0 ∈ Dirty` also matches,
    `olaDist T T' n ≤ Dirty.length - 1`. -/
theorem olaDist_le_dirty_of_cover {T T' : BTree} {n : Nat}
    (hw : WellLabeled T n)
    (Clean Dirty : List Nat)
    (hcov : ∀ m ∈ T.splitters, m ∈ Clean ∨ m ∈ Dirty)
    (hclean : ∀ m ∈ Clean, olaEntry T m = olaEntry T' m) :
    olaDist T T' n ≤ Dirty.length ∧
    ((∃ m0 ∈ Dirty, olaEntry T m0 = olaEntry T' m0) → olaDist T T' n ≤ Dirty.length - 1) := by
  let p := fun m => olaEntry T m != olaEntry T' m
  let idxs := (List.range (n - 1)).map (fun i => i + 1)
  have hdist_eq : olaDist T T' n = (idxs.filter p).length := by
    unfold olaDist olaVector
    rw [hammingDist_map_eq_filter_len]
    dsimp only [idxs, p]
    rw [List.filter_map, List.length_map]
    rfl
  rw [hdist_eq]
  have hn_idxs : Nodup (idxs.filter p) := nodup_filter p (nodup_range_shift (n - 1) 1)
  have hsub_dirty : ∀ k ∈ idxs.filter p, k ∈ Dirty.filter p := by
    intro k hk
    rw [List.mem_filter] at hk ⊢
    rcases hk with ⟨hk_idx, hk_p⟩
    rw [mem_range_shift_iff] at hk_idx
    have := hw.hn
    have hk_sp : k ∈ T.splitters := mem_splitters_of_wellLabeled hw k hk_idx.1 (by omega)
    cases hcov k hk_sp with
    | inl h_in_clean =>
      have heq := hclean k h_in_clean
      simp [p, heq] at hk_p
    | inr h_in_dirty =>
      exact ⟨h_in_dirty, hk_p⟩
  have hle_filt : (idxs.filter p).length ≤ (Dirty.filter p).length :=
    nodup_length_le_of_subset hn_idxs hsub_dirty
  constructor
  · exact Nat.le_trans hle_filt (filter_length_le p Dirty)
  · rintro ⟨m0, hm0_in, hm0_eq⟩
    have hp0 : p m0 = false := by simp [p, hm0_eq]
    have hlt := filter_length_lt_of_false hm0_in hp0
    omega

/-! ### 3. Zipper Contexts and Rooted SPR Moves -/

/-- Child direction in a binary tree. -/
inductive Dir where
  | left | right
  deriving DecidableEq, Repr

/-- Construct a binary node putting `sub` on side `d` and `sib` on the opposite side. -/
def mkNode : Dir → BTree → BTree → BTree
  | .left, sub, sib => .node sub sib
  | .right, sub, sib => .node sib sub

/-- Top-down one-hole tree context. -/
abbrev Ctx := List (Dir × BTree)

/-- Plug subtree `sub` into the hole of context `c`. -/
def plug : Ctx → BTree → BTree
  | [], sub => sub
  | (d, sib) :: rest, sub => mkNode d (plug rest sub) sib

/-- A single rooted Subtree Prune and Regraft (rSPR) move transforming `T` into `T'`:
    prunes non-root subtree `pruned` (with sibling `sib` at parent context `cPrune`),
    suppresses the parent to obtain `T_rem = plug cPrune sib = plug cRegraft target`,
    and regrafts `pruned` alongside `target` at context `cRegraft` (including possibly
    above the root via `cRegraft = []`). -/
structure SPRMove (T T' : BTree) where
  cPrune : Ctx
  dPrune : Dir
  pruned : BTree
  sib : BTree
  cRegraft : Ctx
  dRegraft : Dir
  target : BTree
  hT : T = plug cPrune (mkNode dPrune pruned sib)
  hRem : plug cPrune sib = plug cRegraft target
  hT' : T' = plug cRegraft (mkNode dRegraft pruned target)

/-! ### Structural properties of `mkNode`, `plug`, and `SPRMove` -/

theorem mkNode_ht (d : Dir) (a b : BTree) : (mkNode d a b).ht = 1 + max a.ht b.ht := by
  cases d <;> simp [mkNode, BTree.ht] <;> omega

theorem mkNode_cs (d : Dir) (a b : BTree) : (mkNode d a b).cs = max a.cf b.cf := by
  cases d <;> simp [mkNode, BTree.cs] <;> omega

theorem mkNode_cf (d : Dir) (a b : BTree) : (mkNode d a b).cf = min a.cf b.cf := by
  cases d <;> simp [mkNode, BTree.cf] <;> omega

theorem mkNode_leafCount (d : Dir) (a b : BTree) :
    (mkNode d a b).leafCount = a.leafCount + b.leafCount := by
  cases d <;> simp [mkNode, BTree.leafCount] <;> omega

theorem mem_mkNode_leaves {d : Dir} {a b : BTree} {x : Nat} :
    x ∈ (mkNode d a b).leaves ↔ x ∈ a.leaves ∨ x ∈ b.leaves := by
  cases d <;> simp [mkNode, BTree.leaves, Or.comm]

theorem mkNode_same_inj {d : Dir} {a1 b1 a2 b2 : BTree}
    (h : mkNode d a1 b1 = mkNode d a2 b2) : a1 = a2 ∧ b1 = b2 := by
  cases d <;> simp [mkNode] at h
  · exact h
  · exact ⟨h.2, h.1⟩

theorem mkNode_diff_inj {d1 d2 : Dir} {a1 b1 a2 b2 : BTree} (hne : d1 ≠ d2)
    (h : mkNode d1 a1 b1 = mkNode d2 a2 b2) : a1 = b2 ∧ b1 = a2 := by
  cases d1 <;> cases d2
  · exact False.elim (hne rfl)
  · simp [mkNode] at h; exact ⟨h.1, h.2⟩
  · simp [mkNode] at h; exact ⟨h.2, h.1⟩
  · exact False.elim (hne rfl)

theorem subtree_mkNode_fst (d : Dir) (a b : BTree) : SubtreeOf a (mkNode d a b) := by
  cases d with
  | left => exact SubtreeOf.left SubtreeOf.refl
  | right => exact SubtreeOf.right SubtreeOf.refl

theorem subtree_mkNode_snd (d : Dir) (a b : BTree) : SubtreeOf b (mkNode d a b) := by
  cases d with
  | left => exact SubtreeOf.right SubtreeOf.refl
  | right => exact SubtreeOf.left SubtreeOf.refl

theorem subtree_trans {A B C : BTree} (h1 : SubtreeOf A B) (h2 : SubtreeOf B C) :
    SubtreeOf A C := by
  induction h2 with
  | refl => exact h1
  | left _ ih => exact SubtreeOf.left ih
  | right _ ih => exact SubtreeOf.right ih

theorem subtree_plug (c : Ctx) (sub : BTree) : SubtreeOf sub (plug c sub) := by
  induction c with
  | nil => exact SubtreeOf.refl
  | cons hd rest ih =>
    exact subtree_trans ih (subtree_mkNode_fst hd.1 (plug rest sub) hd.2)

theorem plug_ht_ge (c : Ctx) (sub : BTree) : c.length + sub.ht ≤ (plug c sub).ht := by
  induction c with
  | nil => simp [plug]
  | cons hd rest ih =>
    simp only [plug, List.length_cons, mkNode_ht]
    omega

theorem plug_rem_ht_le (c : Ctx) (d : Dir) (v sib : BTree) :
    (plug c sib).ht ≤ (plug c (mkNode d v sib)).ht := by
  induction c with
  | nil => simp [plug, mkNode_ht]; omega
  | cons hd rest ih =>
    simp only [plug, mkNode_ht]
    omega

/-- Leaf sum of sibling subtrees in a context. -/
def ctxLeafCount : Ctx → Nat
  | [] => 0
  | (_, sib) :: rest => sib.leafCount + ctxLeafCount rest

theorem plug_leafCount (c : Ctx) (sub : BTree) :
    (plug c sub).leafCount = ctxLeafCount c + sub.leafCount := by
  induction c with
  | nil => simp [plug, ctxLeafCount]
  | cons hd rest ih =>
    simp only [plug, ctxLeafCount, mkNode_leafCount, ih]
    omega

/-- Concatenated leaves of sibling subtrees in a context. -/
def ctxLeaves : Ctx → List Nat
  | [] => []
  | (_, sib) :: rest => sib.leaves ++ ctxLeaves rest

theorem mem_plug_leaves {c : Ctx} {sub : BTree} {x : Nat} :
    x ∈ (plug c sub).leaves ↔ x ∈ ctxLeaves c ∨ x ∈ sub.leaves := by
  induction c with
  | nil => simp [plug, ctxLeaves]
  | cons hd rest ih =>
    simp only [plug, ctxLeaves, mem_mkNode_leaves, List.mem_append, ih]
    constructor
    · rintro ((hc | hs) | hsib)
      · exact Or.inl (Or.inr hc)
      · exact Or.inr hs
      · exact Or.inl (Or.inl hsib)
    · rintro ((hsib | hc) | hs)
      · exact Or.inr hsib
      · exact Or.inl (Or.inl hc)
      · exact Or.inl (Or.inr hs)

theorem nodup_mkNode_iff {d : Dir} {a b : BTree} :
    Nodup (mkNode d a b).leaves ↔
      Nodup a.leaves ∧ Nodup b.leaves ∧ (∀ x ∈ a.leaves, x ∉ b.leaves) := by
  cases d with
  | left =>
    simp only [mkNode, BTree.leaves]
    constructor
    · intro h
      exact ⟨nodup_append_left h, nodup_append_right h,
             fun x hxa hxb => nodup_disjoint h hxa hxb⟩
    · rintro ⟨ha, hb, hd⟩
      exact nodup_append_disj ha hb hd
  | right =>
    simp only [mkNode, BTree.leaves]
    constructor
    · intro h
      exact ⟨nodup_append_right h, nodup_append_left h,
             fun x hxa hxb => nodup_disjoint h hxb hxa⟩
    · rintro ⟨ha, hb, hd⟩
      exact nodup_append_disj hb ha (fun x hxb hxa => hd x hxa hxb)

theorem nodup_plug_iff {c : Ctx} {sub : BTree} :
    Nodup (plug c sub).leaves ↔
      Nodup (ctxLeaves c) ∧ Nodup sub.leaves ∧ (∀ x ∈ ctxLeaves c, x ∉ sub.leaves) := by
  induction c with
  | nil => simp [plug, ctxLeaves, Nodup.nil]
  | cons hd rest ih =>
    simp only [plug, ctxLeaves, nodup_mkNode_iff, ih, mem_plug_leaves]
    constructor
    · rintro ⟨⟨hnc, hnsub, hdc_sub⟩, hnsib, hdisj_sib⟩
      refine ⟨nodup_append_disj hnsib hnc ?_, hnsub, ?_⟩
      · intro x hxsib hxc
        exact False.elim (hdisj_sib x (Or.inl hxc) hxsib)
      · intro x hxin hsub
        simp only [List.mem_append] at hxin
        cases hxin with
        | inl hxsib => exact hdisj_sib x (Or.inr hsub) hxsib
        | inr hxc => exact hdc_sub x hxc hsub
    · rintro ⟨hn_all, hnsub, hd_all⟩
      have hnsib := nodup_append_left hn_all
      have hnc := nodup_append_right hn_all
      refine ⟨⟨hnc, hnsub, fun x hxc hsub => hd_all x (List.mem_append_right _ hxc) hsub⟩,
              hnsib, ?_⟩
      intro x hx_or hxsib
      cases hx_or with
      | inl hxc => exact nodup_disjoint hn_all hxsib hxc
      | inr hxsub => exact hd_all x (List.mem_append_left _ hxsib) hxsub

/-- Any rooted SPR move preserves `WellLabeled` on `{0, ..., n - 1}`. -/
theorem SPRMove.wellLabeled {T T' : BTree} {n : Nat}
    (hw : WellLabeled T n) (m : SPRMove T T') : WellLabeled T' n := by
  rcases m with ⟨cPrune, dPrune, pruned, sib, cRegraft, dRegraft, target, hT, hRem, hT'⟩
  have hmem_iff : ∀ x, x ∈ T.leaves ↔ x ∈ T'.leaves := by
    intro x
    have hrem_iff : x ∈ (plug cPrune sib).leaves ↔ x ∈ (plug cRegraft target).leaves := by
      rw [hRem]
    rw [hT, hT', mem_plug_leaves, mem_plug_leaves, mem_mkNode_leaves, mem_mkNode_leaves]
    rw [mem_plug_leaves, mem_plug_leaves] at hrem_iff
    constructor
    · rintro (hc | hp | hs)
      · cases hrem_iff.mp (Or.inl hc) with
        | inl hcr => exact Or.inl hcr
        | inr htg => exact Or.inr (Or.inr htg)
      · exact Or.inr (Or.inl hp)
      · cases hrem_iff.mp (Or.inr hs) with
        | inl hcr => exact Or.inl hcr
        | inr htg => exact Or.inr (Or.inr htg)
    · rintro (hcr | hp | htg)
      · cases hrem_iff.mpr (Or.inl hcr) with
        | inl hc => exact Or.inl hc
        | inr hs => exact Or.inr (Or.inr hs)
      · exact Or.inr (Or.inl hp)
      · cases hrem_iff.mpr (Or.inr htg) with
        | inl hc => exact Or.inl hc
        | inr hs => exact Or.inr (Or.inr hs)
  have hcount : T'.leafCount = n := by
    have hcT := hw.count
    have hrem_c : (plug cPrune sib).leafCount = (plug cRegraft target).leafCount := by
      rw [hRem]
    rw [hT, plug_leafCount, mkNode_leafCount] at hcT
    rw [plug_leafCount, plug_leafCount] at hrem_c
    rw [hT', plug_leafCount, mkNode_leafCount]
    omega
  have hnodup' : Nodup T'.leaves := by
    have hnT := hw.nodup
    rw [hT, nodup_plug_iff, nodup_mkNode_iff] at hnT
    rcases hnT with ⟨hncP, ⟨hnPruned, hnSib, hdPS⟩, hdCP⟩
    have hnRem : Nodup (plug cPrune sib).leaves := by
      rw [nodup_plug_iff]
      exact ⟨hncP, hnSib, fun x hxc hxs =>
        hdCP x hxc (mem_mkNode_leaves.mpr (Or.inr hxs))⟩
    rw [hRem, nodup_plug_iff] at hnRem
    rcases hnRem with ⟨hncR, hnTarget, hdRT⟩
    have hd_pruned_rem : ∀ x ∈ pruned.leaves, x ∉ (plug cRegraft target).leaves := by
      rw [← hRem]
      intro x hxp hxrem
      rw [mem_plug_leaves] at hxrem
      cases hxrem with
      | inl hxc => exact hdCP x hxc (mem_mkNode_leaves.mpr (Or.inl hxp))
      | inr hxs => exact hdPS x hxp hxs
    rw [hT', nodup_plug_iff, nodup_mkNode_iff]
    refine ⟨hncR, ⟨hnPruned, hnTarget, ?_⟩, ?_⟩
    · intro x hxp hxt
      exact hd_pruned_rem x hxp (mem_plug_leaves.mpr (Or.inr hxt))
    · intro x hxc hxu'
      rw [mem_mkNode_leaves] at hxu'
      cases hxu' with
      | inl hxp => exact hd_pruned_rem x hxp (mem_plug_leaves.mpr (Or.inl hxc))
      | inr hxt => exact hdRT x hxc hxt
  exact {
    hn := hw.hn
    nodup := hnodup'
    count := hcount
    mem_of_lt := fun x hx => (hmem_iff x).mp (hw.mem_of_lt x hx)
    lt_of_mem := fun x hx => hw.lt_of_mem x ((hmem_iff x).mpr hx)
  }

/-! ### 4. Spine and Off-Spine Clade-Splitter Decomposition -/

/-- Splitters of ancestor nodes along spine `c` above `sub`. -/
def ctxSpineSplitters : Ctx → BTree → List Nat
  | [], _ => []
  | (d, sib) :: rest, sub => (mkNode d (plug rest sub) sib).cs :: ctxSpineSplitters rest sub

/-- Splitters of untouched sibling subtrees hanging off context `c`. -/
def ctxOffSplitters : Ctx → List Nat
  | [] => []
  | (_, sib) :: rest => sib.splitters ++ ctxOffSplitters rest

theorem ctxSpineSplitters_length (c : Ctx) (sub : BTree) :
    (ctxSpineSplitters c sub).length = c.length := by
  induction c with
  | nil => rfl
  | cons _ rest ih => simp [ctxSpineSplitters, ih]

theorem splitters_mkNode_mem {d : Dir} {a b : BTree} {m : Nat}
    (hm : m ∈ (mkNode d a b).splitters) :
    m = (mkNode d a b).cs ∨ m ∈ a.splitters ∨ m ∈ b.splitters := by
  cases d <;> simp only [mkNode, BTree.splitters, BTree.cs, List.mem_cons, List.mem_append] at hm ⊢
  · exact hm
  · rcases hm with rfl | hb | ha
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr hb)
    · exact Or.inr (Or.inl ha)

theorem splitters_plug_cover (c : Ctx) (sub : BTree) :
    ∀ m ∈ (plug c sub).splitters,
      m ∈ ctxSpineSplitters c sub ∨ m ∈ ctxOffSplitters c ∨ m ∈ sub.splitters := by
  induction c with
  | nil => intro m hm; exact Or.inr (Or.inr hm)
  | cons hd rest ih =>
    intro m hm
    rcases splitters_mkNode_mem hm with rfl | h_in_plug | h_in_sib
    · exact Or.inl (List.mem_cons_self ..)
    · rcases ih m h_in_plug with hsp | hoff | hsub
      · exact Or.inl (List.mem_cons_of_mem _ hsp)
      · exact Or.inr (Or.inl (List.mem_append_right _ hoff))
      · exact Or.inr (Or.inr hsub)
    · exact Or.inr (Or.inl (List.mem_append_left _ h_in_sib))

theorem mem_splitters_subtree (B : BTree) :
    ∀ m ∈ B.splitters, ∃ S sl sr, S = .node sl sr ∧ S.cs = m ∧ SubtreeOf S B := by
  induction B with
  | leaf _ => intro _ hm; cases hm
  | node l r ihl ihr =>
    intro m hm
    simp only [BTree.splitters, List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | hml | hmr
    · exact ⟨.node l r, l, r, rfl, rfl, SubtreeOf.refl⟩
    · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := ihl m hml
      exact ⟨S, sl, sr, hS, hcs, SubtreeOf.left hsub⟩
    · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := ihr m hmr
      exact ⟨S, sl, sr, hS, hcs, SubtreeOf.right hsub⟩

theorem mem_ctxOffSplitters_subtree (c : Ctx) :
    ∀ m ∈ ctxOffSplitters c,
      ∃ S sl sr, S = .node sl sr ∧ S.cs = m ∧ (∀ X, SubtreeOf S (plug c X)) := by
  induction c with
  | nil => intro _ hm; cases hm
  | cons hd rest ih =>
    intro m hm
    simp only [ctxOffSplitters, List.mem_append] at hm
    cases hm with
    | inl hsib =>
      obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree hd.2 m hsib
      exact ⟨S, sl, sr, hS, hcs, fun X =>
        subtree_trans hsub (subtree_mkNode_snd hd.1 (plug rest X) hd.2)⟩
    | inr hrest =>
      obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := ih m hrest
      exact ⟨S, sl, sr, hS, hcs, fun X =>
        subtree_trans (hsub X) (subtree_mkNode_fst hd.1 (plug rest X) hd.2)⟩

/-! ### 5. General `2 * ht(T) - 1` Dirty-Cover Lemma + Same-Side `2 * ht(T) - 2` Bound -/

/-- Universal dirty-cover theorem for any `SPRMove T T'`:
    Produces `(Clean, Dirty)` covering `T.splitters` where all `Clean` splitters come from
    shared subtrees of `T` and `T'`, with `Dirty.length ≤ 2 * T.ht - 1` universally,
    and `Dirty.length ≤ 2 * T.ht - 2` whenever `T.ht ≥ 2` and the move does NOT cross
    opposite root children (`cPrune = []`, `cRegraft = []`, or `d1 = d2`). -/
theorem spr_dirty_cover_general :
    ∀ (cp cr : Ctx) (T T' : BTree) (dp dr : Dir) (pruned sib target : BTree),
      T = plug cp (mkNode dp pruned sib) →
      plug cp sib = plug cr target →
      T' = plug cr (mkNode dr pruned target) →
      ∃ Clean Dirty : List Nat,
        (∀ m ∈ T.splitters, m ∈ Clean ∨ m ∈ Dirty) ∧
        (∀ m ∈ Clean, ∃ S sl sr, S = .node sl sr ∧ S.cs = m ∧ SubtreeOf S T ∧ SubtreeOf S T') ∧
        Dirty.length ≤ 2 * T.ht - 1 ∧
        ((cp = [] ∨ cr = []) → 2 ≤ T.ht → Dirty.length ≤ 2 * T.ht - 2) ∧
        ((∀ d1 R1 cp' d2 R2 cr', cp = (d1, R1) :: cp' → cr = (d2, R2) :: cr' → d1 = d2 →
          2 ≤ T.ht → Dirty.length ≤ 2 * T.ht - 2))
  | [], cr, T, T', dp, dr, pruned, sib, target, hT, hRem, hT' => by
    let u := mkNode dp pruned sib
    let Clean := pruned.splitters ++ ctxOffSplitters cr ++ target.splitters
    let Dirty := u.cs :: ctxSpineSplitters cr target
    have hht_T : 1 + sib.ht ≤ T.ht := by
      rw [hT]; simp [plug, mkNode_ht]; omega
    have hcr_len : cr.length ≤ sib.ht := by
      have := plug_ht_ge cr target
      rw [← hRem] at this
      simp [plug] at this; omega
    have hlen : Dirty.length = 1 + cr.length := by
      simp [Dirty, ctxSpineSplitters_length]; omega
    refine ⟨Clean, Dirty, ?_, ?_, by omega, ?_, ?_⟩
    · intro m hm
      rw [hT] at hm; simp only [plug] at hm
      rcases splitters_mkNode_mem hm with rfl | hp | hs
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ hp))
      · simp only [plug] at hRem
        rw [hRem] at hs
        rcases splitters_plug_cover cr target m hs with hsp | hoff | htg
        · exact Or.inr (List.mem_cons_of_mem _ hsp)
        · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ hoff))
        · exact Or.inl (List.mem_append_right _ htg)
    · intro m hm
      simp only [Clean, List.mem_append] at hm
      rcases hm with (hp | hoff) | htg
      · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree pruned m hp
        refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
        · rw [hT]; exact subtree_trans hsub (subtree_mkNode_fst dp pruned sib)
        · rw [hT']
          exact subtree_trans hsub
            (subtree_trans (subtree_mkNode_fst dr pruned target)
              (subtree_plug cr (mkNode dr pruned target)))
      · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_ctxOffSplitters_subtree cr m hoff
        refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
        · rw [hT]
          have hsib : SubtreeOf S sib := by
            simp only [plug] at hRem; rw [hRem]; exact hsub target
          exact subtree_trans hsib (subtree_mkNode_snd dp pruned sib)
        · rw [hT']; exact hsub (mkNode dr pruned target)
      · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree target m htg
        refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
        · rw [hT]
          have hsib : SubtreeOf S sib := by
            simp only [plug] at hRem; rw [hRem]
            exact subtree_trans hsub (subtree_plug cr target)
          exact subtree_trans hsib (subtree_mkNode_snd dp pruned sib)
        · rw [hT']
          exact subtree_trans hsub
            (subtree_trans (subtree_mkNode_snd dr pruned target)
              (subtree_plug cr (mkNode dr pruned target)))
    · intro _ h2; omega
    · intro _ _ _ _ _ _ hcontra; cases hcontra
  | (d1, R1) :: cp', [], T, T', dp, dr, pruned, sib, target, hT, hRem, hT' => by
    let cp := (d1, R1) :: cp'
    let u := mkNode dp pruned sib
    let Clean := pruned.splitters ++ ctxOffSplitters cp ++ sib.splitters
    let Dirty := u.cs :: ctxSpineSplitters cp u
    have hht_T : cp.length + 1 ≤ T.ht := by
      have := plug_ht_ge cp u
      have hu : 1 ≤ u.ht := by simp [u, mkNode_ht]
      rw [← hT] at this; omega
    have hlen : Dirty.length = 1 + cp.length := by
      simp [Dirty, ctxSpineSplitters_length]; omega
    refine ⟨Clean, Dirty, ?_, ?_, by omega, ?_, ?_⟩
    · intro m hm
      rw [hT] at hm
      rcases splitters_plug_cover cp u m hm with hsp | hoff | hu_sp
      · exact Or.inr (List.mem_cons_of_mem _ hsp)
      · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ hoff))
      · rcases splitters_mkNode_mem hu_sp with rfl | hp | hs
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ hp))
        · exact Or.inl (List.mem_append_right _ hs)
    · intro m hm
      simp only [Clean, List.mem_append] at hm
      rcases hm with (hp | hoff) | hs
      · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree pruned m hp
        refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
        · rw [hT]
          exact subtree_trans hsub
            (subtree_trans (subtree_mkNode_fst dp pruned sib) (subtree_plug cp u))
        · rw [hT']; simp only [plug]
          exact subtree_trans hsub (subtree_mkNode_fst dr pruned target)
      · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_ctxOffSplitters_subtree cp m hoff
        refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
        · rw [hT]; exact hsub u
        · rw [hT']; simp only [plug]
          have htg : SubtreeOf S target := by
            simp only [plug] at hRem; rw [← hRem]; exact hsub sib
          exact subtree_trans htg (subtree_mkNode_snd dr pruned target)
      · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree sib m hs
        refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
        · rw [hT]
          exact subtree_trans hsub
            (subtree_trans (subtree_mkNode_snd dp pruned sib) (subtree_plug cp u))
        · rw [hT']; simp only [plug]
          have htg : SubtreeOf S target := by
            simp only [plug] at hRem; rw [← hRem]
            exact subtree_trans hsub (subtree_plug cp sib)
          exact subtree_trans htg (subtree_mkNode_snd dr pruned target)
    · intro _ h2; omega
    · intro _ _ _ _ _ _ _ hcontra; cases hcontra
  | (d1, R1) :: cp', (d2, R2) :: cr', T, T', dp, dr, pruned, sib, target, hT, hRem, hT' => by
    by_cases hdir : d1 = d2
    · -- Same child direction at the root: recurse on `(cp', cr')`!
      subst hdir
      simp only [plug] at hRem
      obtain ⟨hRem', hR_eq⟩ := mkNode_same_inj hRem
      subst hR_eq
      let u := mkNode dp pruned sib
      let u' := mkNode dr pruned target
      let Tc := plug cp' u
      let Tc' := plug cr' u'
      obtain ⟨Clean_c, Dirty_c, hcov_c, hclean_c, hlen_c, _, _⟩ :=
        spr_dirty_cover_general cp' cr' Tc Tc' dp dr pruned sib target rfl hRem' rfl
      let Clean := R1.splitters ++ Clean_c
      let Dirty := T.cs :: Dirty_c
      have hT_eq : T = mkNode d1 Tc R1 := hT
      have hTc_pos : 1 ≤ Tc.ht := by
        dsimp only [Tc]
        have := plug_ht_ge cp' u
        have : 1 ≤ u.ht := by simp [u, mkNode_ht]
        omega
      have hT_ht : 1 + Tc.ht ≤ T.ht := by
        rw [hT_eq, mkNode_ht]; omega
      have hlen : Dirty.length = 1 + Dirty_c.length := by simp [Dirty]; omega
      refine ⟨Clean, Dirty, ?_, ?_, by omega, ?_, ?_⟩
      · intro m hm
        rw [hT_eq] at hm
        rcases splitters_mkNode_mem hm with hm_root | hm_Tc | hm_R1
        · rw [← hT_eq] at hm_root
          exact Or.inr (hm_root ▸ List.mem_cons_self ..)
        · cases hcov_c m hm_Tc with
          | inl hc => exact Or.inl (List.mem_append_right _ hc)
          | inr hd => exact Or.inr (List.mem_cons_of_mem _ hd)
        · exact Or.inl (List.mem_append_left _ hm_R1)
      · intro m hm
        simp only [Clean, List.mem_append] at hm
        cases hm with
        | inl hm_R1 =>
          obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree R1 m hm_R1
          refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
          · rw [hT]; exact subtree_trans hsub (subtree_mkNode_snd d1 Tc R1)
          · rw [hT']; exact subtree_trans hsub (subtree_mkNode_snd d1 Tc' R1)
        | inr hm_c =>
          obtain ⟨S, sl, sr, hS, hcs, hsub1, hsub2⟩ := hclean_c m hm_c
          refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
          · rw [hT]; exact subtree_trans hsub1 (subtree_mkNode_fst d1 Tc R1)
          · rw [hT']; exact subtree_trans hsub2 (subtree_mkNode_fst d1 Tc' R1)
      · rintro (h | h) <;> cases h
      · intro _ _ _ _ _ _ _ _ _ _; omega
    · -- Opposite child directions at the root (`d1 ≠ d2`):
      simp only [plug] at hRem
      obtain ⟨hTL'_eq, hTR_eq⟩ := mkNode_diff_inj hdir hRem
      -- `R2 = plug cp' sib` and `R1 = plug cr' target`!
      let u := mkNode dp pruned sib
      let u' := mkNode dr pruned target
      let TL := plug cp' u
      let TR := plug cr' target
      let Clean := pruned.splitters ++ ctxOffSplitters cp' ++ sib.splitters ++
                   ctxOffSplitters cr' ++ target.splitters
      let Dirty := T.cs :: (ctxSpineSplitters cp' u ++ [u.cs] ++ ctxSpineSplitters cr' target)
      have hT_eq : T = mkNode d1 TL TR := by
        rw [hT]; dsimp only [plug, TL, TR, u]; rw [hTR_eq]
      have hTL_ht : cp'.length + 1 ≤ TL.ht := by
        dsimp only [TL]
        have := plug_ht_ge cp' u
        have : 1 ≤ u.ht := by simp [u, mkNode_ht]
        omega
      have hTR_ht : cr'.length ≤ TR.ht := by
        dsimp only [TR]
        have := plug_ht_ge cr' target
        omega
      have hT_ht : 1 + max TL.ht TR.ht ≤ T.ht := by
        rw [hT_eq, mkNode_ht]; omega
      have hlen : Dirty.length = 1 + (cp'.length + 1) + cr'.length := by
        simp [Dirty, ctxSpineSplitters_length]; omega
      refine ⟨Clean, Dirty, ?_, ?_, by omega, ?_, ?_⟩
      · intro m hm
        rw [hT_eq] at hm
        rcases splitters_mkNode_mem hm with hm_root | hm_TL | hm_TR
        · rw [← hT_eq] at hm_root
          exact Or.inr (hm_root ▸ List.mem_cons_self ..)
        · rcases splitters_plug_cover cp' u m hm_TL with hsp1 | hoff1 | hu_sp
          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hsp1)))
          · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hoff1))))
          · rcases splitters_mkNode_mem hu_sp with rfl | hp | hs
            · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
            · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))))
            · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))
        · rcases splitters_plug_cover cr' target m hm_TR with hsp2 | hoff2 | htg
          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ hsp2))
          · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ hoff2))
          · exact Or.inl (List.mem_append_right _ htg)
      · intro m hm
        have hT'_eq : T' = mkNode d2 (plug cr' u') (plug cp' sib) := by
          rw [hT']; dsimp only [plug, u']; rw [hTL'_eq]
        simp only [Clean, List.mem_append] at hm
        rcases hm with (((hp | hoff1) | hs) | hoff2) | htg
        · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree pruned m hp
          refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
          · rw [hT_eq]
            exact subtree_trans hsub
              (subtree_trans (subtree_mkNode_fst dp pruned sib)
                (subtree_trans (subtree_plug cp' u) (subtree_mkNode_fst d1 TL TR)))
          · rw [hT'_eq]
            exact subtree_trans hsub
              (subtree_trans (subtree_mkNode_fst dr pruned target)
                (subtree_trans (subtree_plug cr' u') (subtree_mkNode_fst d2 _ _)))
        · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_ctxOffSplitters_subtree cp' m hoff1
          refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
          · rw [hT_eq]; exact subtree_trans (hsub u) (subtree_mkNode_fst d1 TL TR)
          · rw [hT'_eq]; exact subtree_trans (hsub sib) (subtree_mkNode_snd d2 _ _)
        · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree sib m hs
          refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
          · rw [hT_eq]
            exact subtree_trans hsub
              (subtree_trans (subtree_mkNode_snd dp pruned sib)
                (subtree_trans (subtree_plug cp' u) (subtree_mkNode_fst d1 TL TR)))
          · rw [hT'_eq]
            exact subtree_trans hsub
              (subtree_trans (subtree_plug cp' sib) (subtree_mkNode_snd d2 _ _))
        · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_ctxOffSplitters_subtree cr' m hoff2
          refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
          · rw [hT_eq]; exact subtree_trans (hsub target) (subtree_mkNode_snd d1 TL TR)
          · rw [hT'_eq]; exact subtree_trans (hsub u') (subtree_mkNode_fst d2 _ _)
        · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree target m htg
          refine ⟨S, sl, sr, hS, hcs, ?_, ?_⟩
          · rw [hT_eq]
            exact subtree_trans hsub
              (subtree_trans (subtree_plug cr' target) (subtree_mkNode_snd d1 TL TR))
          · rw [hT'_eq]
            exact subtree_trans hsub
              (subtree_trans (subtree_mkNode_snd dr pruned target)
                (subtree_trans (subtree_plug cr' u') (subtree_mkNode_fst d2 _ _)))
      · rintro (h | h) <;> cases h
      · intro d1' R1' cp'' d2' R2' cr'' h1 h2 heq
        injection h1 with hd1 _
        injection h2 with hd2 _
        have hd1' : d1 = d1' := congrArg Prod.fst hd1
        have hd2' : d2 = d2' := congrArg Prod.fst hd2
        exact False.elim (hdir (hd1'.trans (heq.trans hd2'.symm)))

/-! ### 6. Extra-Match Lemma for Opposite-Root Leaf SPR Moves (`Dirty.length = 2 * ht(T) - 1`) -/

theorem mkNode_restrict_sn (da : Dir) {A B W : BTree} {p : Nat → Bool}
    (hA : A.restrict p = some W) (hB : B.restrict p = none) :
    (mkNode da A B).restrict p = some W := by
  cases da <;> simp [mkNode, BTree.restrict, hA, hB]

theorem mkNode_restrict_ns (da : Dir) {A B W : BTree} {p : Nat → Bool}
    (hA : A.restrict p = none) (hB : B.restrict p = some W) :
    (mkNode da A B).restrict p = some W := by
  cases da <;> simp [mkNode, BTree.restrict, hA, hB]

theorem mkNode_restrict_nn (da : Dir) {A B : BTree} {p : Nat → Bool}
    (hA : A.restrict p = none) (hB : B.restrict p = none) :
    (mkNode da A B).restrict p = none := by
  cases da <;> simp [mkNode, BTree.restrict, hA, hB]

theorem mkNode_restrict_ss (da : Dir) {A B WA WB : BTree} {p : Nat → Bool}
    (hA : A.restrict p = some WA) (hB : B.restrict p = some WB) :
    (mkNode da A B).restrict p = some (mkNode da WA WB) := by
  cases da <;> simp [mkNode, BTree.restrict, hA, hB]

theorem mkNode_restrict_congr (da : Dir) {A1 A2 B : BTree} {p : Nat → Bool}
    (h : A1.restrict p = A2.restrict p) :
    (mkNode da A1 B).restrict p = (mkNode da A2 B).restrict p := by
  cases da <;> simp only [mkNode, BTree.restrict, h]

theorem restrict_plug_leaf_lt (c : Ctx) (d : Dir) (α m : Nat) (X : BTree) (hlt : m < α) :
    (plug c (mkNode d (.leaf α) X)).restrict (fun x => decide (x ≤ m)) =
    (plug c X).restrict (fun x => decide (x ≤ m)) := by
  have hleaf : (BTree.leaf α).restrict (fun x => decide (x ≤ m)) = none := by
    have : ¬ α ≤ m := by omega
    simp [BTree.restrict, this]
  have hmk : (mkNode d (.leaf α) X).restrict (fun x => decide (x ≤ m)) =
      X.restrict (fun x => decide (x ≤ m)) := by
    cases hX : X.restrict (fun x => decide (x ≤ m)) with
    | none => exact mkNode_restrict_nn d hleaf hX
    | some W => exact mkNode_restrict_ns d hleaf hX
  induction c with
  | nil => exact hmk
  | cons hd rest ih =>
    simp only [plug]
    exact mkNode_restrict_congr hd.1 ih

theorem olaEntry_mkNode_leaf_sib {d : Dir} {α : Nat} {W : BTree} (hW : W ≠ .leaf α) :
    ((mkNode d (.leaf α) W).annotate.siblingLabel α).getD 0 = W.annotate.label := by
  cases d with
  | left =>
    simp [mkNode, BTree.annotate, LTNode.siblingLabel]
  | right =>
    have hneq : (W.annotate == .lleaf α) = false := by
      cases h : (W.annotate == .lleaf α)
      · rfl
      · exact False.elim (hW (annotate_eq_lleaf_iff.mp h))
    simp [mkNode, BTree.annotate, LTNode.siblingLabel, hneq]

theorem restrict_plug_leaf_only {c : Ctx} {d : Dir} {α : Nat} {X : BTree}
    (hc : ∀ x ∈ ctxLeaves c, α < x) (hX : ∀ x ∈ X.leaves, α < x) :
    (plug c (mkNode d (.leaf α) X)).restrict (fun x => decide (x ≤ α)) = some (.leaf α) := by
  have hX_none : X.restrict (fun x => decide (x ≤ α)) = none := restrict_le_none_of_all_gt hX
  have hmk : (mkNode d (.leaf α) X).restrict (fun x => decide (x ≤ α)) = some (.leaf α) :=
    mkNode_restrict_sn d (by simp [BTree.restrict]) hX_none
  induction c with
  | nil => exact hmk
  | cons hd rest ih =>
    simp only [ctxLeaves, List.mem_append] at hc
    have hsib_none : hd.2.restrict (fun x => decide (x ≤ α)) = none :=
      restrict_le_none_of_all_gt (fun x hx => hc x (Or.inl hx))
    have hrest := ih (fun x hx => hc x (Or.inr hx))
    exact mkNode_restrict_sn hd.1 hrest hsib_none

/-- Spine walk on the pruned side when `0 ∈ TL'.leaves`, `1 ∈ TL'.leaves`, `α ≥ 2`,
    and all spine splitters in `TL` are `≥ α`: finds `α` among the spine splitters and
    identifies the unique surviving subtree `W` (`W ≠ .leaf α`). -/
theorem spine_walk_prune_side :
    ∀ (cp : Ctx) (dp : Dir) (α : Nat) (sib : BTree),
      2 ≤ α →
      Nodup (plug cp (mkNode dp (.leaf α) sib)).leaves →
      0 ∈ (plug cp sib).leaves →
      1 ∈ (plug cp sib).leaves →
      (∀ m ∈ ctxSpineSplitters cp (mkNode dp (.leaf α) sib) ++ [(mkNode dp (.leaf α) sib).cs], α ≤ m) →
      α ∈ ctxSpineSplitters cp (mkNode dp (.leaf α) sib) ++ [(mkNode dp (.leaf α) sib).cs] ∧
      ∃ W, W ≠ .leaf α ∧
        (plug cp sib).restrict (fun x => decide (x ≤ α)) = some W ∧
        (∃ dw, (plug cp (mkNode dp (.leaf α) sib)).restrict (fun x => decide (x ≤ α)) =
          some (mkNode dw (.leaf α) W))
  | [], dp, α, sib, hα2, hn, h0, h1, _ => by
    simp only [plug] at hn h0 h1 ⊢
    have hsib_cf : sib.cf = 0 := by have := cf_le_of_mem_leaves h0; omega
    have hu_cs : (mkNode dp (.leaf α) sib).cs = α := by
      rw [mkNode_cs]; simp [BTree.cf, hsib_cf]
    obtain ⟨W, hW_res⟩ := restrict_le_isSome_of_cf_le (T := sib) (m := α) (by omega)
    have hα_not_sib : α ∉ sib.leaves := by
      rw [nodup_mkNode_iff] at hn
      exact hn.2.2 α (by simp [BTree.leaves])
    have hW_ne : W ≠ .leaf α := by
      intro heq
      exact hα_not_sib (restrict_leaves_subset hW_res α (by simp [heq, BTree.leaves])).1
    refine ⟨by simp [ctxSpineSplitters, hu_cs], W, hW_ne, hW_res, dp, ?_⟩
    exact mkNode_restrict_ss dp (by simp [BTree.restrict]) hW_res
  | (d, R_sib) :: rest, dp, α, sib, hα2, hn, h0, h1, hge => by
    let u := mkNode dp (.leaf α) sib
    let sub := plug rest u
    let sub' := plug rest sib
    have hn_mk : Nodup (mkNode d sub R_sib).leaves := hn
    rw [nodup_mkNode_iff] at hn_mk
    rcases hn_mk with ⟨hn_sub, hn_R, hdisj_sub_R⟩
    have hroot_ge : α ≤ (mkNode d sub R_sib).cs :=
      hge _ (List.mem_append_left _ (List.mem_cons_self ..))
    rw [mkNode_cs] at hroot_ge
    have hα_in_sub : α ∈ sub.leaves := by
      rw [mem_plug_leaves, mem_mkNode_leaves]
      exact Or.inr (Or.inl (by simp [BTree.leaves]))
    have hα_not_R : α ∉ R_sib.leaves := hdisj_sub_R α hα_in_sub
    simp only [plug, mem_mkNode_leaves] at h0 h1
    cases h0 with
    | inl h0_sub' =>
      have h0_sub : 0 ∈ sub.leaves := by
        rw [mem_plug_leaves] at h0_sub' ⊢
        cases h0_sub' with
        | inl hc => exact Or.inl hc
        | inr hs => exact Or.inr (mem_mkNode_leaves.mpr (Or.inr hs))
      have hsub_cf : sub.cf = 0 := by have := cf_le_of_mem_leaves h0_sub; omega
      have hR_cf_ge : α ≤ R_sib.cf := by omega
      have hR_all_gt : ∀ x ∈ R_sib.leaves, α < x := by
        intro x hx
        have hle := cf_le_of_mem_leaves hx
        have hne : x ≠ α := fun e => hα_not_R (e ▸ hx)
        omega
      have hR_none : R_sib.restrict (fun x => decide (x ≤ α)) = none :=
        restrict_le_none_of_all_gt hR_all_gt
      have h1_sub' : 1 ∈ sub'.leaves := by
        cases h1 with
        | inl h => exact h
        | inr h1R => have := hR_all_gt 1 h1R; omega
      have hge_rest : ∀ m ∈ ctxSpineSplitters rest u ++ [u.cs], α ≤ m := by
        intro m hm
        apply hge m
        simp only [ctxSpineSplitters, List.cons_append, List.mem_cons] at hm ⊢
        exact Or.inr hm
      obtain ⟨hmem_α, W, hW_ne, hsub'_res, dw, hsub_res⟩ :=
        spine_walk_prune_side rest dp α sib hα2 hn_sub h0_sub' h1_sub' hge_rest
      refine ⟨?_, W, hW_ne, ?_, dw, ?_⟩
      · simp only [ctxSpineSplitters, List.cons_append, List.mem_cons]
        exact Or.inr hmem_α
      · exact mkNode_restrict_sn d hsub'_res hR_none
      · exact mkNode_restrict_sn d hsub_res hR_none
    | inr h0_R =>
      have hR_cf : R_sib.cf = 0 := by have := cf_le_of_mem_leaves h0_R; omega
      have hsub_cf_ge : α ≤ sub.cf := by omega
      have hsub_cf_le : sub.cf ≤ α := cf_le_of_mem_leaves hα_in_sub
      have hsub_cf : sub.cf = α := by omega
      have hcs_eq : (mkNode d sub R_sib).cs = α := by
        rw [mkNode_cs, hsub_cf, hR_cf]; omega
      have hsub_res : sub.restrict (fun x => decide (x ≤ α)) = some (.leaf α) :=
        restrict_le_cf_eq_leaf hn_sub hsub_cf
      have hα_not_sub' : α ∉ sub'.leaves := by
        rw [nodup_plug_iff] at hn_sub
        rcases hn_sub with ⟨_, hn_u, hd_cu⟩
        rw [nodup_mkNode_iff] at hn_u
        intro hmem'
        rw [mem_plug_leaves] at hmem'
        cases hmem' with
        | inl hxc => exact hd_cu α hxc (mem_mkNode_leaves.mpr (Or.inl (by simp [BTree.leaves])))
        | inr hxs => exact hn_u.2.2 α (by simp [BTree.leaves]) hxs
      have hsub'_none : sub'.restrict (fun x => decide (x ≤ α)) = none := by
        apply restrict_le_none_of_all_gt
        intro x hx
        have h_in_sub : x ∈ sub.leaves := by
          rw [mem_plug_leaves] at hx ⊢
          cases hx with
          | inl hc => exact Or.inl hc
          | inr hs => exact Or.inr (mem_mkNode_leaves.mpr (Or.inr hs))
        have hle := cf_le_of_mem_leaves h_in_sub
        have hne : x ≠ α := fun e => hα_not_sub' (e ▸ hx)
        omega
      obtain ⟨W, hW_res⟩ := restrict_le_isSome_of_cf_le (T := R_sib) (m := α) (by omega)
      have hW_ne : W ≠ .leaf α := by
        intro heq
        exact hα_not_R (restrict_leaves_subset hW_res α (by simp [heq, BTree.leaves])).1
      refine ⟨?_, W, hW_ne, ?_, d, ?_⟩
      · simp only [ctxSpineSplitters, List.cons_append, List.mem_cons]
        exact Or.inl hcs_eq.symm
      · exact mkNode_restrict_ns d hsub'_none hW_res
      · exact mkNode_restrict_ss d hsub_res hW_res

/-- Mirror spine walk on the regrafted side when `0 ∈ TR.leaves`, `1 ∈ TR.leaves`, `α ≥ 2`,
    `α ∉ TR.leaves`, and all spine splitters in `TR = plug cr (.leaf γ)` are `≥ α`. -/
theorem spine_walk_regraft_side :
    ∀ (cr : Ctx) (dr : Dir) (α γ : Nat),
      2 ≤ α →
      Nodup (plug cr (.leaf γ)).leaves →
      α ∉ (plug cr (.leaf γ)).leaves →
      0 ∈ (plug cr (.leaf γ)).leaves →
      1 ∈ (plug cr (.leaf γ)).leaves →
      (∀ m ∈ ctxSpineSplitters cr (.leaf γ), α ≤ m) →
      ∃ W, W ≠ .leaf α ∧
        (plug cr (.leaf γ)).restrict (fun x => decide (x ≤ α)) = some W ∧
        (∃ dw, (plug cr (mkNode dr (.leaf α) (.leaf γ))).restrict (fun x => decide (x ≤ α)) =
          some (mkNode dw (.leaf α) W))
  | [], _, _, γ, _, _, _, h0, h1, _ => by
    simp only [plug, BTree.leaves, List.mem_singleton] at h0 h1
    omega
  | (d, R_sib) :: rest, dr, α, γ, hα2, hn, hnoα, h0, h1, hge => by
    let sub := plug rest (.leaf γ)
    let sub' := plug rest (mkNode dr (.leaf α) (.leaf γ))
    have hn_mk : Nodup (mkNode d sub R_sib).leaves := hn
    rw [nodup_mkNode_iff] at hn_mk
    rcases hn_mk with ⟨hn_sub, _, _⟩
    have hα_not_sub : α ∉ sub.leaves := fun h =>
      hnoα (by simp only [plug, mem_mkNode_leaves]; exact Or.inl h)
    have hα_not_R : α ∉ R_sib.leaves := fun h =>
      hnoα (by simp only [plug, mem_mkNode_leaves]; exact Or.inr h)
    have hroot_ge : α ≤ (mkNode d sub R_sib).cs := hge _ (List.mem_cons_self ..)
    rw [mkNode_cs] at hroot_ge
    simp only [plug, mem_mkNode_leaves] at h0 h1
    cases h0 with
    | inl h0_sub =>
      have hsub_cf : sub.cf = 0 := by
        dsimp only [sub]; have := cf_le_of_mem_leaves h0_sub; omega
      have hR_cf_ge : α ≤ R_sib.cf := by omega
      have hR_all_gt : ∀ x ∈ R_sib.leaves, α < x := by
        intro x hx
        have hle := cf_le_of_mem_leaves hx
        have hne : x ≠ α := fun e => hα_not_R (e ▸ hx)
        omega
      have hR_none : R_sib.restrict (fun x => decide (x ≤ α)) = none :=
        restrict_le_none_of_all_gt hR_all_gt
      have h1_sub : 1 ∈ sub.leaves := by
        cases h1 with
        | inl h => exact h
        | inr h1R => have := hR_all_gt 1 h1R; omega
      obtain ⟨W, hW_ne, hsub_res, dw, hsub'_res⟩ :=
        spine_walk_regraft_side rest dr α γ hα2 hn_sub hα_not_sub h0_sub h1_sub
          (fun m hm => hge m (List.mem_cons_of_mem _ hm))
      refine ⟨W, hW_ne, ?_, dw, ?_⟩
      · exact mkNode_restrict_sn d hsub_res hR_none
      · exact mkNode_restrict_sn d hsub'_res hR_none
    | inr h0_R =>
      have hR_cf : R_sib.cf = 0 := by have := cf_le_of_mem_leaves h0_R; omega
      have hsub_cf_ge : α ≤ sub.cf := by omega
      have hsub_all_gt : ∀ x ∈ sub.leaves, α < x := by
        intro x hx
        have hle := cf_le_of_mem_leaves hx
        have hne : x ≠ α := fun e => hα_not_sub (e ▸ hx)
        omega
      have hsub_none : sub.restrict (fun x => decide (x ≤ α)) = none :=
        restrict_le_none_of_all_gt hsub_all_gt
      have hsub'_leaf : sub'.restrict (fun x => decide (x ≤ α)) = some (.leaf α) := by
        apply restrict_plug_leaf_only
        · intro x hx; exact hsub_all_gt x (mem_plug_leaves.mpr (Or.inl hx))
        · intro x hx; exact hsub_all_gt x (mem_plug_leaves.mpr (Or.inr hx))
      obtain ⟨W, hW_res⟩ := restrict_le_isSome_of_cf_le (T := R_sib) (m := α) (by omega)
      have hW_ne : W ≠ .leaf α := by
        intro heq
        exact hα_not_R (restrict_leaves_subset hW_res α (by simp [heq, BTree.leaves])).1
      refine ⟨W, hW_ne, ?_, d, ?_⟩
      · exact mkNode_restrict_ns d hsub_none hW_res
      · exact mkNode_restrict_ss d hsub'_leaf hW_res

/-- **Extra-Match Lemma for Opposite-Root Leaf SPR Moves:** When `T = mkNode d1 TL TR`
    and `T' = mkNode d2 TR' TL'` (`d1 ≠ d2`) differ by pruning a single leaf `.leaf α`
    from `TL` and regrafting it onto `.leaf γ` in `TR`, at least one dirty splitter
    `m0 ∈ Dirty` still satisfies `olaEntry T m0 = olaEntry T' m0`! -/
theorem extra_match_opposite_leaf_spr {n α γ : Nat}
    {d1 d2 dp dr : Dir} (hdir : d1 ≠ d2)
    {cp cr : Ctx} {sib : BTree}
    {T T' : BTree}
    (hw : WellLabeled T n)
    (hT : T = mkNode d1 (plug cp (mkNode dp (.leaf α) sib)) (plug cr (.leaf γ)))
    (hT' : T' = mkNode d2 (plug cr (mkNode dr (.leaf α) (.leaf γ))) (plug cp sib)) :
    let u := mkNode dp (.leaf α) sib
    let Dirty := T.cs :: (ctxSpineSplitters cp u ++ [u.cs] ++ ctxSpineSplitters cr (.leaf γ))
    ∃ m0 ∈ Dirty, olaEntry T m0 = olaEntry T' m0 := by
  dsimp only
  let u := mkNode dp (.leaf α) sib
  let TL := plug cp u
  let TL' := plug cp sib
  let TR := plug cr (.leaf γ)
  let TR' := plug cr (mkNode dr (.leaf α) (.leaf γ))
  let Dirty := T.cs :: (ctxSpineSplitters cp u ++ [u.cs] ++ ctxSpineSplitters cr (.leaf γ))
  -- Construct `SPRMove T T'` to get `WellLabeled T' n`
  have hmove : SPRMove T T' := {
    cPrune := (d1, TR) :: cp
    dPrune := dp
    pruned := .leaf α
    sib := sib
    cRegraft := (d2, TL') :: cr
    dRegraft := dr
    target := .leaf γ
    hT := hT
    hRem := by
      cases d1 <;> cases d2
      · exact False.elim (hdir rfl)
      · rfl
      · rfl
      · exact False.elim (hdir rfl)
    hT' := hT'
  }
  have hw' : WellLabeled T' n := hmove.wellLabeled hw
  have hmk_diff : ∀ {da db : Dir}, da ≠ db → ∀ {A1 A2 B1 B2 : BTree} {p : Nat → Bool},
      A1.restrict p = A2.restrict p → B1.restrict p = B2.restrict p →
      (mkNode da A1 B1).restrict p = (mkNode db B2 A2).restrict p := by
    intro da db hne A1 A2 B1 B2 p hA hB
    cases da <;> cases db
    · exact False.elim (hne rfl)
    · simp [mkNode, BTree.restrict, hA, hB]
    · simp [mkNode, BTree.restrict, hA, hB]
    · exact False.elim (hne rfl)
  have hmk_sn : ∀ (da : Dir) {A B W : BTree} {p : Nat → Bool},
      A.restrict p = some W → B.restrict p = none →
      (mkNode da A B).restrict p = some W := by
    intro da A B W p hA hB
    cases da <;> simp [mkNode, BTree.restrict, hA, hB]
  have hmk_ss : ∀ (da : Dir) {A B WA WB : BTree} {p : Nat → Bool},
      A.restrict p = some WA → B.restrict p = some WB →
      (mkNode da A B).restrict p = some (mkNode da WA WB) := by
    intro da A B WA WB p hA hB
    cases da <;> simp [mkNode, BTree.restrict, hA, hB]
  -- Step 1: Any `m < α` satisfies `olaEntry T m = olaEntry T' m`!
  have hlt_eq : ∀ m, m < α → olaEntry T m = olaEntry T' m := by
    intro m hlt
    have hTL_m := restrict_plug_leaf_lt cp dp α m sib hlt
    have hTR_m := restrict_plug_leaf_lt cr dr α m (.leaf γ) hlt
    have hT_res : T.restrict (fun x => decide (x ≤ m)) = T'.restrict (fun x => decide (x ≤ m)) := by
      rw [hT, hT']
      exact hmk_diff hdir hTL_m hTR_m.symm
    unfold olaEntry
    rw [hT_res]
  -- Disjointness facts for `α`
  have hnT_mk : Nodup (mkNode d1 TL TR).leaves := hT ▸ hw.nodup
  rw [nodup_mkNode_iff] at hnT_mk
  rcases hnT_mk with ⟨hnTL, hnTR, hdisj_LR⟩
  have hα_in_TL : α ∈ TL.leaves := by
    rw [mem_plug_leaves, mem_mkNode_leaves]
    exact Or.inr (Or.inl (by simp [BTree.leaves]))
  have hα_not_TR : α ∉ TR.leaves := hdisj_LR α hα_in_TL
  have hα_not_TL' : α ∉ TL'.leaves := by
    have hn_p := hnTL
    rw [nodup_plug_iff] at hn_p
    rcases hn_p with ⟨_, hnu, hd_cu⟩
    rw [nodup_mkNode_iff] at hnu
    intro hm
    rw [mem_plug_leaves] at hm
    cases hm with
    | inl hc => exact hd_cu α hc (mem_mkNode_leaves.mpr (Or.inl (by simp [BTree.leaves])))
    | inr hs => exact hnu.2.2 α (by simp [BTree.leaves]) hs
  -- Step 2: Case `α ≤ 1` (`m0 = 1 ∈ Dirty` and `olaEntry T 1 = 0 = olaEntry T' 1`)
  by_cases hα1 : α ≤ 1
  · have h1_sp : 1 ∈ T.splitters :=
      mem_splitters_of_wellLabeled hw 1 (Nat.le_refl 1) hw.hn
    -- Check that `1` cannot belong to any clean subtree inside `TL'` or `TR`
    have hnot_clean : ∀ S sl sr, S = .node sl sr →
        (SubtreeOf S TL' ∨ SubtreeOf S TR) → S.cs ≠ 1 := by
      intro S sl sr hS hsub hcs1
      have hα_not_S : α ∉ S.leaves := by
        cases hsub with
        | inl h1 => exact fun hx => hα_not_TL' (subtree_leaves_subset h1 α hx)
        | inr h2 => exact fun hx => hα_not_TR (subtree_leaves_subset h2 α hx)
      have hnS : Nodup S.leaves := by
        cases hsub with
        | inl h1 =>
          have hnTL' : Nodup TL'.leaves := by
            have hnT'_mk : Nodup (mkNode d2 TR' TL').leaves := hT' ▸ hw'.nodup
            exact (nodup_mkNode_iff.mp hnT'_mk).2.1
          exact subtree_nodup h1 hnTL'
        | inr h2 => exact subtree_nodup h2 hnTR
      subst hS
      have hneq_cf : sl.cf ≠ sr.cf := fun e =>
        nodup_disjoint hnS (cf_mem_leaves sl) (e ▸ cf_mem_leaves sr)
      by_cases hα0 : α = 0
      · subst hα0
        have h0_not_sl : sl.cf ≠ 0 := fun e =>
          hα_not_S (List.mem_append_left _ (e ▸ cf_mem_leaves sl))
        have h0_not_sr : sr.cf ≠ 0 := fun e =>
          hα_not_S (List.mem_append_right _ (e ▸ cf_mem_leaves sr))
        simp only [BTree.cs] at hcs1
        omega
      · have hα_eq1 : α = 1 := by omega
        subst hα_eq1
        have h1_in_S : (BTree.node sl sr).cs ∈ (BTree.node sl sr).leaves := by
          simp only [BTree.cs, BTree.leaves, List.mem_append]
          by_cases h : sl.cf ≤ sr.cf
          · have hm : max sl.cf sr.cf = sr.cf := by omega
            rw [hm]; exact Or.inr (cf_mem_leaves sr)
          · have hm : max sl.cf sr.cf = sl.cf := by omega
            rw [hm]; exact Or.inl (cf_mem_leaves sl)
        rw [hcs1] at h1_in_S
        exact hα_not_S h1_in_S
    -- Show `1 ∈ Dirty` by tracing `1 ∈ T.splitters`
    have h1_dirty : 1 ∈ Dirty := by
      have hsp := h1_sp
      rw [hT] at hsp
      rcases splitters_mkNode_mem hsp with hroot | h_in_TL | h_in_TR
      · rw [← hT] at hroot
        exact hroot ▸ List.mem_cons_self ..
      · rcases splitters_plug_cover cp u 1 h_in_TL with hsp1 | hoff1 | hu_sp
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hsp1))
        · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_ctxOffSplitters_subtree cp 1 hoff1
          exact False.elim (hnot_clean S sl sr hS (Or.inl (hsub sib)) hcs)
        · rcases splitters_mkNode_mem hu_sp with hu_cs | hp | hs
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr hu_cs)))
          · cases hp
          · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree sib 1 hs
            exact False.elim (hnot_clean S sl sr hS
              (Or.inl (subtree_trans hsub (subtree_plug cp sib))) hcs)
      · rcases splitters_plug_cover cr (.leaf γ) 1 h_in_TR with hsp2 | hoff2 | htg
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hsp2)
        · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_ctxOffSplitters_subtree cr 1 hoff2
          exact False.elim (hnot_clean S sl sr hS (Or.inr (hsub (.leaf γ))) hcs)
        · cases htg
    have he1 := olaEntry_one_eq_zero hw.nodup
      (hw.mem_of_lt 0 (by have := hw.hn; omega))
      (hw.mem_of_lt 1 (by have := hw.hn; omega))
    have he2 := olaEntry_one_eq_zero hw'.nodup
      (hw'.mem_of_lt 0 (by have := hw'.hn; omega))
      (hw'.mem_of_lt 1 (by have := hw'.hn; omega))
    exact ⟨1, h1_dirty, by rw [he1, he2]⟩
  · -- Step 3: Case `2 ≤ α`!
    have hα2 : 2 ≤ α := by omega
    -- Either some `m0 ∈ Dirty` satisfies `m0 < α`, or all `m ∈ Dirty` satisfy `α ≤ m`
    have hex_or_all : (∃ m0 ∈ Dirty, m0 < α) ∨ (∀ m ∈ Dirty, α ≤ m) := by
      -- Decidable check over the finite list `Dirty`
      suffices ∀ L : List Nat, (∃ m0 ∈ L, m0 < α) ∨ (∀ m ∈ L, α ≤ m) from this Dirty
      intro L
      induction L with
      | nil => exact Or.inr (fun _ h => by cases h)
      | cons x xs ih =>
        by_cases hx : x < α
        · exact Or.inl ⟨x, List.mem_cons_self .., hx⟩
        · cases ih with
          | inl hex =>
            rcases hex with ⟨m0, hm0, hlt⟩
            exact Or.inl ⟨m0, List.mem_cons_of_mem _ hm0, hlt⟩
          | inr hall =>
            refine Or.inr (fun m hm => ?_)
            cases List.mem_cons.mp hm with
            | inl heq => subst heq; omega
            | inr hmem => exact hall m hmem
    cases hex_or_all with
    | inl hex =>
      rcases hex with ⟨m0, hm0, hlt⟩
      exact ⟨m0, hm0, hlt_eq m0 hlt⟩
    | inr hall =>
      have h0_T : 0 ∈ T.leaves := hw.mem_of_lt 0 (by have := hw.hn; omega)
      have h1_T : 1 ∈ T.leaves := hw.mem_of_lt 1 (by have := hw.hn; omega)
      rw [hT, mem_mkNode_leaves] at h0_T h1_T
      have hroot_ge : α ≤ T.cs := hall T.cs (List.mem_cons_self ..)
      have hT_cs : T.cs = max TL.cf TR.cf := by rw [hT, mkNode_cs]
      cases h0_T with
      | inl h0_TL =>
        have hTL_cf : TL.cf = 0 := by
          dsimp only [TL, u]; have := cf_le_of_mem_leaves h0_TL; omega
        have hTR_cf_ge : α ≤ TR.cf := by omega
        have hTR_all_gt : ∀ x ∈ TR.leaves, α < x := by
          intro x hx
          have hle := cf_le_of_mem_leaves hx
          have hne : x ≠ α := fun e => hα_not_TR (e ▸ hx)
          omega
        have hTR_none : TR.restrict (fun x => decide (x ≤ α)) = none :=
          restrict_le_none_of_all_gt hTR_all_gt
        have hTR'_leaf : TR'.restrict (fun x => decide (x ≤ α)) = some (.leaf α) := by
          apply restrict_plug_leaf_only
          · intro x hx; exact hTR_all_gt x (mem_plug_leaves.mpr (Or.inl hx))
          · intro x hx; exact hTR_all_gt x (mem_plug_leaves.mpr (Or.inr hx))
        have h0_TL' : 0 ∈ TL'.leaves := by
          rw [mem_plug_leaves] at h0_TL ⊢
          cases h0_TL with
          | inl hc => exact Or.inl hc
          | inr hu_mem =>
            rw [mem_mkNode_leaves] at hu_mem
            cases hu_mem with
            | inl hα0 => simp only [BTree.leaves, List.mem_singleton] at hα0; omega
            | inr hs => exact Or.inr hs
        have h1_TL' : 1 ∈ TL'.leaves := by
          cases h1_T with
          | inr h1_TR => have := hTR_all_gt 1 h1_TR; omega
          | inl h1_TL =>
            rw [mem_plug_leaves] at h1_TL ⊢
            cases h1_TL with
            | inl hc => exact Or.inl hc
            | inr hu_mem =>
              rw [mem_mkNode_leaves] at hu_mem
              cases hu_mem with
              | inl hα1' => simp only [BTree.leaves, List.mem_singleton] at hα1'; omega
              | inr hs => exact Or.inr hs
        have hge_cp : ∀ m ∈ ctxSpineSplitters cp u ++ [u.cs], α ≤ m := by
          intro m hm
          exact hall m (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
        obtain ⟨hα_in_cp, W, hW_ne, hTL'_res, dw, hTL_res⟩ :=
          spine_walk_prune_side cp dp α sib hα2 hnTL h0_TL' h1_TL' hge_cp
        have hα_dirty : α ∈ Dirty :=
          List.mem_cons_of_mem _ (List.mem_append_left _ hα_in_cp)
        have hola_T : olaEntry T α = W.annotate.label := by
          unfold olaEntry
          rw [hT, hmk_sn d1 hTL_res hTR_none]
          exact olaEntry_mkNode_leaf_sib hW_ne
        have hola_T' : olaEntry T' α = W.annotate.label := by
          unfold olaEntry
          rw [hT', hmk_ss d2 hTR'_leaf hTL'_res]
          exact olaEntry_mkNode_leaf_sib hW_ne
        exact ⟨α, hα_dirty, by rw [hola_T, hola_T']⟩
      | inr h0_TR =>
        have hTR_cf : TR.cf = 0 := by
          dsimp only [TR]; have := cf_le_of_mem_leaves h0_TR; omega
        have hTL_cf_ge : α ≤ TL.cf := by omega
        have hTL_cf_le : TL.cf ≤ α := cf_le_of_mem_leaves hα_in_TL
        have hTL_cf : TL.cf = α := by omega
        have hroot_eq_α : T.cs = α := by omega
        have hTL_leaf : TL.restrict (fun x => decide (x ≤ α)) = some (.leaf α) :=
          restrict_le_cf_eq_leaf hnTL hTL_cf
        have hTL'_none : TL'.restrict (fun x => decide (x ≤ α)) = none := by
          apply restrict_le_none_of_all_gt
          intro x hx
          have h_in_TL : x ∈ TL.leaves := by
            rw [mem_plug_leaves] at hx ⊢
            cases hx with
            | inl hc => exact Or.inl hc
            | inr hs => exact Or.inr (mem_mkNode_leaves.mpr (Or.inr hs))
          have hle := cf_le_of_mem_leaves h_in_TL
          have hne : x ≠ α := fun e => hα_not_TL' (e ▸ hx)
          omega
        have h1_TR : 1 ∈ TR.leaves := by
          cases h1_T with
          | inr h => exact h
          | inl h1_TL =>
            have : (plug cp (mkNode dp (.leaf α) sib)).cf ≤ 1 := cf_le_of_mem_leaves h1_TL
            dsimp only [TL, u] at hTL_cf
            omega
        have hge_cr : ∀ m ∈ ctxSpineSplitters cr (.leaf γ), α ≤ m := by
          intro m hm
          exact hall m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
        obtain ⟨W, hW_ne, hTR_res, dw, hTR'_res⟩ :=
          spine_walk_regraft_side cr dr α γ hα2 hnTR hα_not_TR h0_TR h1_TR hge_cr
        have hα_dirty : α ∈ Dirty := hroot_eq_α ▸ List.mem_cons_self ..
        have hola_T : olaEntry T α = W.annotate.label := by
          unfold olaEntry
          rw [hT, hmk_ss d1 hTL_leaf hTR_res]
          exact olaEntry_mkNode_leaf_sib hW_ne
        have hola_T' : olaEntry T' α = W.annotate.label := by
          unfold olaEntry
          rw [hT', hmk_sn d2 hTR'_res hTL'_none]
          exact olaEntry_mkNode_leaf_sib hW_ne
        exact ⟨α, hα_dirty, by rw [hola_T, hola_T']⟩

/-! ### 7. Main Theorem 1: Sharp Deterministic Single-rSPR Bound & Conjecture 5 -/

/-- **Main Theorem 1 (Sharp Deterministic Single-rSPR Bound):**
    For every leaf-labeled rooted binary phylogenetic tree `T` on `{0, ..., n - 1}` (`n ≥ 2`)
    and every tree `T'` obtained from `T` by a single rooted SPR move,
    `olaDist T T' n ≤ 2 * T.ht - 2` and `olaDist T T' n ≤ n - 2`. -/
theorem olaDist_single_rSPR_le {T T' : BTree} {n : Nat}
    (hw : WellLabeled T n) (m : SPRMove T T') :
    olaDist T T' n ≤ 2 * T.ht - 2 ∧ olaDist T T' n ≤ n - 2 := by
  have hw' := m.wellLabeled hw
  have hle_n2 := olaDist_le_n_sub_two hw hw'
  refine ⟨?_, hle_n2⟩
  -- Height `0` is impossible since `n ≥ 2`; height `1` implies `n = 2` so `olaDist = 0`
  have hht_pos : 1 ≤ T.ht := by
    cases hT_c : T with
    | leaf _ =>
      have hc := hw.count
      have hn2 := hw.hn
      rw [hT_c] at hc; simp [BTree.leafCount] at hc; omega
    | node l r => simp [BTree.ht]
  by_cases hht1 : T.ht = 1
  · -- A binary tree of height `1` has `leafCount = 2`!
    have hn_eq2 : n = 2 := by
      cases hT_c : T with
      | leaf _ => rw [hT_c] at hht1; simp [BTree.ht] at hht1
      | node l r =>
        rw [hT_c] at hht1
        simp only [BTree.ht] at hht1
        have hl0 : l.ht = 0 := by omega
        have hr0 : r.ht = 0 := by omega
        have hl_lc : l.leafCount = 1 := by
          cases l with
          | leaf _ => rfl
          | node _ _ => simp [BTree.ht] at hl0
        have hr_lc : r.leafCount = 1 := by
          cases r with
          | leaf _ => rfl
          | node _ _ => simp [BTree.ht] at hr0
        have hc := hw.count
        rw [hT_c] at hc
        simp only [BTree.leafCount, hl_lc, hr_lc] at hc
        omega
    omega
  · have hht2 : 2 ≤ T.ht := by omega
    cases hcp : m.cPrune with
    | nil =>
      obtain ⟨Clean, Dirty, hcov, hcl_sub, _, hbase, _⟩ :=
        spr_dirty_cover_general [] m.cRegraft T T' m.dPrune m.dRegraft
          m.pruned m.sib m.target (hcp ▸ m.hT) (hcp ▸ m.hRem) m.hT'
      have hclean : ∀ k ∈ Clean, olaEntry T k = olaEntry T' k := by
        intro k hk
        obtain ⟨S, sl, sr, hS, hcs, hs1, hs2⟩ := hcl_sub k hk
        exact hcs ▸ olaEntry_eq_of_shared_subtree hS hs1 hs2 hw.nodup hw'.nodup
      have hle := (olaDist_le_dirty_of_cover hw Clean Dirty hcov hclean).1
      have hd_le := hbase (Or.inl rfl) hht2
      omega
    | cons hd1 cp' =>
      cases hcr : m.cRegraft with
      | nil =>
        obtain ⟨Clean, Dirty, hcov, hcl_sub, _, hbase, _⟩ :=
          spr_dirty_cover_general (hd1 :: cp') [] T T' m.dPrune m.dRegraft
            m.pruned m.sib m.target (hcp ▸ m.hT) (hcp ▸ hcr ▸ m.hRem) (hcr ▸ m.hT')
        have hclean : ∀ k ∈ Clean, olaEntry T k = olaEntry T' k := by
          intro k hk
          obtain ⟨S, sl, sr, hS, hcs, hs1, hs2⟩ := hcl_sub k hk
          exact hcs ▸ olaEntry_eq_of_shared_subtree hS hs1 hs2 hw.nodup hw'.nodup
        have hle := (olaDist_le_dirty_of_cover hw Clean Dirty hcov hclean).1
        have hd_le := hbase (Or.inr rfl) hht2
        omega
      | cons hd2 cr' =>
        by_cases hdir : hd1.1 = hd2.1
        · obtain ⟨Clean, Dirty, hcov, hcl_sub, _, _, hsame⟩ :=
            spr_dirty_cover_general (hd1 :: cp') (hd2 :: cr') T T' m.dPrune m.dRegraft
              m.pruned m.sib m.target (hcp ▸ m.hT) (hcp ▸ hcr ▸ m.hRem) (hcr ▸ m.hT')
          have hclean : ∀ k ∈ Clean, olaEntry T k = olaEntry T' k := by
            intro k hk
            obtain ⟨S, sl, sr, hS, hcs, hs1, hs2⟩ := hcl_sub k hk
            exact hcs ▸ olaEntry_eq_of_shared_subtree hS hs1 hs2 hw.nodup hw'.nodup
          have hle := (olaDist_le_dirty_of_cover hw Clean Dirty hcov hclean).1
          have hd_le := hsame hd1.1 hd1.2 cp' hd2.1 hd2.2 cr' rfl rfl hdir hht2
          omega
        · -- Opposite root children (`hd1.1 ≠ hd2.1`):
          have hRem_top : mkNode hd1.1 (plug cp' m.sib) hd1.2 =
              mkNode hd2.1 (plug cr' m.target) hd2.2 := by
            have hr := m.hRem
            rw [hcp, hcr] at hr
            exact hr
          obtain ⟨hTL'_eq, hTR_eq⟩ := mkNode_diff_inj hdir hRem_top
          let u := mkNode m.dPrune m.pruned m.sib
          let u' := mkNode m.dRegraft m.pruned m.target
          let TL := plug cp' u
          let TR := plug cr' m.target
          let Clean := m.pruned.splitters ++ ctxOffSplitters cp' ++ m.sib.splitters ++
                       ctxOffSplitters cr' ++ m.target.splitters
          let Dirty := T.cs :: (ctxSpineSplitters cp' u ++ [u.cs] ++ ctxSpineSplitters cr' m.target)
          -- Re-use `spr_dirty_cover_general` to get coverage and clean subtrees?
          -- Notice `Clean` and `Dirty` are definitionally identical to the `d1 ≠ d2` branch!
          have hT_eq : T = mkNode hd1.1 TL TR := by
            have ht := m.hT; rw [hcp] at ht; simp [plug, hTR_eq, TL, TR] at ht ⊢; exact ht
          have hT'_eq : T' = mkNode hd2.1 (plug cr' u') (plug cp' m.sib) := by
            have ht' := m.hT'; rw [hcr] at ht'; simp [plug, hTL'_eq, u'] at ht' ⊢; exact ht'
          -- Check heights of `m.pruned` and `m.target`
          have hTL_ht : cp'.length + 1 + m.pruned.ht ≤ TL.ht := by
            dsimp only [TL]
            have := plug_ht_ge cp' u
            have : 1 + m.pruned.ht ≤ u.ht := by simp [u, mkNode_ht]; omega
            omega
          have hTR_ht : cr'.length + m.target.ht ≤ TR.ht := plug_ht_ge cr' m.target
          have hT_ht : 1 + max TL.ht TR.ht = T.ht := by
            rw [hT_eq, mkNode_ht]
          have hDirty_len : Dirty.length = 1 + (cp'.length + 1) + cr'.length := by
            simp [Dirty, ctxSpineSplitters_length]; omega
          -- Coverage & cleanliness of `(Clean, Dirty)`
          have hcov : ∀ k ∈ T.splitters, k ∈ Clean ∨ k ∈ Dirty := by
            intro k hk
            rw [hT_eq] at hk
            rcases splitters_mkNode_mem hk with hk_root | hk_TL | hk_TR
            · rw [← hT_eq] at hk_root
              exact Or.inr (hk_root ▸ List.mem_cons_self ..)
            · rcases splitters_plug_cover cp' u k hk_TL with hsp1 | hoff1 | hu_sp
              · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hsp1)))
              · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hoff1))))
              · rcases splitters_mkNode_mem hu_sp with rfl | hp | hs
                · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
                · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))))
                · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))
            · rcases splitters_plug_cover cr' m.target k hk_TR with hsp2 | hoff2 | htg
              · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ hsp2))
              · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ hoff2))
              · exact Or.inl (List.mem_append_right _ htg)
          have hclean : ∀ k ∈ Clean, olaEntry T k = olaEntry T' k := by
            intro k hk
            simp only [Clean, List.mem_append] at hk
            rcases hk with (((hp | hoff1) | hs) | hoff2) | htg
            · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree m.pruned k hp
              exact hcs ▸ olaEntry_eq_of_shared_subtree hS
                (hT_eq ▸ subtree_trans hsub (subtree_trans (subtree_mkNode_fst m.dPrune _ _) (subtree_trans (subtree_plug cp' u) (subtree_mkNode_fst hd1.1 TL TR))))
                (hT'_eq ▸ subtree_trans hsub (subtree_trans (subtree_mkNode_fst m.dRegraft _ _) (subtree_trans (subtree_plug cr' u') (subtree_mkNode_fst hd2.1 _ _))))
                hw.nodup hw'.nodup
            · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_ctxOffSplitters_subtree cp' k hoff1
              exact hcs ▸ olaEntry_eq_of_shared_subtree hS
                (hT_eq ▸ subtree_trans (hsub u) (subtree_mkNode_fst hd1.1 TL TR))
                (hT'_eq ▸ subtree_trans (hsub m.sib) (subtree_mkNode_snd hd2.1 _ _))
                hw.nodup hw'.nodup
            · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree m.sib k hs
              exact hcs ▸ olaEntry_eq_of_shared_subtree hS
                (hT_eq ▸ subtree_trans hsub (subtree_trans (subtree_mkNode_snd m.dPrune _ _) (subtree_trans (subtree_plug cp' u) (subtree_mkNode_fst hd1.1 TL TR))))
                (hT'_eq ▸ subtree_trans hsub (subtree_trans (subtree_plug cp' m.sib) (subtree_mkNode_snd hd2.1 _ _)))
                hw.nodup hw'.nodup
            · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_ctxOffSplitters_subtree cr' k hoff2
              exact hcs ▸ olaEntry_eq_of_shared_subtree hS
                (hT_eq ▸ subtree_trans (hsub m.target) (subtree_mkNode_snd hd1.1 TL TR))
                (hT'_eq ▸ subtree_trans (hsub u') (subtree_mkNode_fst hd2.1 _ _))
                hw.nodup hw'.nodup
            · obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree m.target k htg
              exact hcs ▸ olaEntry_eq_of_shared_subtree hS
                (hT_eq ▸ subtree_trans hsub (subtree_trans (subtree_plug cr' m.target) (subtree_mkNode_snd hd1.1 TL TR)))
                (hT'_eq ▸ subtree_trans hsub (subtree_trans (subtree_mkNode_snd m.dRegraft _ _) (subtree_trans (subtree_plug cr' u') (subtree_mkNode_fst hd2.1 _ _))))
                hw.nodup hw'.nodup
          have ⟨hle_dirty, hle_dirty_minus1⟩ := olaDist_le_dirty_of_cover hw Clean Dirty hcov hclean
          by_cases hshort : Dirty.length ≤ 2 * T.ht - 2
          · omega
          · -- Must have `m.pruned = .leaf α` and `m.target = .leaf γ`!
            cases hp_leaf : m.pruned with
            | node _ _ =>
              have : 1 ≤ m.pruned.ht := by rw [hp_leaf]; simp [BTree.ht]
              omega
            | leaf α =>
              cases ht_leaf : m.target with
              | node _ _ =>
                have : 1 ≤ m.target.ht := by rw [ht_leaf]; simp [BTree.ht]
                omega
              | leaf γ =>
                have hT_leaf : T = mkNode hd1.1 (plug cp' (mkNode m.dPrune (.leaf α) m.sib))
                    (plug cr' (.leaf γ)) := by
                  simpa [TL, TR, u, hp_leaf, ht_leaf] using hT_eq
                have hT'_leaf : T' = mkNode hd2.1
                    (plug cr' (mkNode m.dRegraft (.leaf α) (.leaf γ)))
                    (plug cp' m.sib) := by
                  simpa [u', hp_leaf, ht_leaf] using hT'_eq
                have hextra := extra_match_opposite_leaf_spr hdir hw hT_leaf hT'_leaf
                have hextra' : ∃ m0 ∈ Dirty, olaEntry T m0 = olaEntry T' m0 := by
                  simpa [Dirty, u, hp_leaf, ht_leaf] using hextra
                have h1 := hle_dirty_minus1 hextra'
                omega

/-- **Resolution of Richman–Zhang–Matsen IV Conjecture 5 (Weighted Expectation Form):**
    For any well-labeled tree `T` on `{0, ..., n - 1}` and any finite probability/weight
    distribution `neighbors : List (Nat × BTree)` over single-rSPR neighbors of `T`,
    the weighted sum of `d_OLA(T, T')` is at most `(∑ w_i) * (2 * T.ht - 2)`. -/
def weightedDistSum (T : BTree) (n : Nat) : List (Nat × BTree) → Nat
  | [] => 0
  | (w, T') :: rest => w * olaDist T T' n + weightedDistSum T n rest

def weightSum : List (Nat × BTree) → Nat
  | [] => 0
  | (w, _) :: rest => w + weightSum rest

theorem conjecture_5_weighted_expectation {T : BTree} {n : Nat}
    (hw : WellLabeled T n) (neighbors : List (Nat × BTree))
    (hspr : ∀ wt ∈ neighbors, Nonempty (SPRMove T wt.2)) :
    weightedDistSum T n neighbors ≤ weightSum neighbors * (2 * T.ht - 2) := by
  induction neighbors with
  | nil => simp [weightedDistSum, weightSum]
  | cons hd rest ih =>
    obtain ⟨m⟩ := hspr hd (List.mem_cons_self ..)
    have hpt := (olaDist_single_rSPR_le hw m).1
    have hmul : hd.1 * olaDist T hd.2 n ≤ hd.1 * (2 * T.ht - 2) :=
      Nat.mul_le_mul_left hd.1 hpt
    have hrest := ih (fun wt hwt => hspr wt (List.mem_cons_of_mem _ hwt))
    simp only [weightedDistSum, weightSum, Nat.add_mul]
    omega

/-! ### 8. Kernel-Checked Sharpness Witnesses (`d_OLA(T_h, T'_h) = 2h - 2`) -/

/-- Height-`2` sharpness witness (`n = 4, ht = 2, d_OLA = 2 = 2*2 - 2`):
    `T_2 = ((0, 2), (1, 3))` vs `T'_2 = (0, (1, (2, 3)))` (leaf `2` pruned and regrafted onto `3`). -/
def sharpT2 : BTree := .node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3))
def sharpT2' : BTree := .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)))

theorem sharpT2_attains_bound :
    sharpT2.ht = 2 ∧ olaDist sharpT2 sharpT2' 4 = 2 * sharpT2.ht - 2 ∧
    Nonempty (SPRMove sharpT2 sharpT2') := by
  refine ⟨by decide, by decide, ⟨{
    cPrune := [(.left, .node (.leaf 1) (.leaf 3))]
    dPrune := .right
    pruned := .leaf 2
    sib := .leaf 0
    cRegraft := [(.right, .leaf 0), (.right, .leaf 1)]
    dRegraft := .left
    target := .leaf 3
    hT := rfl
    hRem := rfl
    hT' := rfl
  }⟩⟩

/-- Height-`3` sharpness witness (`n = 6, ht = 3, d_OLA = 4 = 2*3 - 2`):
    `T_3 = (((0, 1), 2), (3, (4, 5)))` vs `T'_3 = ((0, 2), (3, (4, (1, 5))))`
    (leaf `1` pruned from `(0, 1)` and regrafted onto leaf `5`). -/
def sharpT3 : BTree :=
  .node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2))
        (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))

def sharpT3' : BTree :=
  .node (.node (.leaf 0) (.leaf 2))
        (.node (.leaf 3) (.node (.leaf 4) (.node (.leaf 1) (.leaf 5))))

theorem sharpT3_attains_bound :
    sharpT3.ht = 3 ∧ olaDist sharpT3 sharpT3' 6 = 2 * sharpT3.ht - 2 ∧
    Nonempty (SPRMove sharpT3 sharpT3') := by
  refine ⟨by decide, by decide, ⟨{
    cPrune := [(.left, .node (.leaf 3) (.node (.leaf 4) (.leaf 5))), (.left, .leaf 2)]
    dPrune := .right
    pruned := .leaf 1
    sib := .leaf 0
    cRegraft := [(.right, .node (.leaf 0) (.leaf 2)), (.right, .leaf 3), (.right, .leaf 4)]
    dRegraft := .left
    target := .leaf 5
    hT := rfl
    hRem := rfl
    hT' := rfl
  }⟩⟩

end OLA
