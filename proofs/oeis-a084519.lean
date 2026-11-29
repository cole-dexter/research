import OMAStatements.S_oeis_a084519

/-!
Proof of the statement of OEIS A084519 (indecomposable ground-state 3-ball juggling sequences).

The mathematics is due to Fan Chung and R. L. Graham, Primitive juggling sequences,
Amer. Math. Monthly 115 (2008), who established the recurrence conjectured by Benoit Cloitre.
The argument formalized here:
* every state `s` is reached by exactly one throw from `up s` (throw 0) and from `pr s x`
  (throw `x + 1`) for each `x` in `s`, so a state with three balls has four predecessors;
* hence the number of walks of length `n` from the ground state to any 3-ball state is
  `n!` times an indicator for `n ≤ 3` and `6 * 4 ^ (n - 3)` for `n ≥ 3` (A084509 for the ground state);
* cutting a ground-state sequence at its first return to the ground state gives
  `g n = ∑ m ∈ [1, n], a m * g (n - m)`, and the recurrence follows by algebra;
* for the rounding formula, `e n = a n - A * B ^ n` satisfies a two-term recurrence with
  complex characteristic roots of modulus below one; a quadratic form in `(e (n+1), e n)` is
  multiplied by `2 / B` at each step, which bounds `|e n|` below `1 / 2` for `n ≥ 2`.
-/

namespace OMAJuggling

open OMA.S_oeis_a084519

/-- shift every scheduled beat one later -/
def up (s : State) : State := s.image Nat.succ
/-- predecessor state from which a toss of height `x+1` leads to `s` -/
def pr (s : State) (x : ℕ) : State := insert 0 ((s.erase x).image Nat.succ)

theorem zero_notMem_up (s : State) : 0 ∉ up s := by
  simp [up]

theorem succ_mem_up (s : State) (j : ℕ) : j + 1 ∈ up s ↔ j ∈ s := by
  simp [up]

theorem zero_mem_pr (s : State) (x : ℕ) : 0 ∈ pr s x := by
  simp [pr]

theorem succ_mem_pr (s : State) (x j : ℕ) : j + 1 ∈ pr s x ↔ j ∈ s ∧ j ≠ x := by
  simp [pr]; tauto

theorem mem_image_pred (p : State) (a : ℕ) (h0 : 0 ∉ p) : a ∈ p.image Nat.pred ↔ a + 1 ∈ p := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have : b ≠ 0 := fun h => h0 (h ▸ hb)
    have : b.pred + 1 = b := by cases b <;> simp_all
    rwa [this]
  · intro h; exact ⟨a + 1, h, rfl⟩

theorem throw_up (s : State) : OMA.S_oeis_a084519.throw (up s) 0 = some s := by
  have h0 := zero_notMem_up s
  simp only [OMA.S_oeis_a084519.throw, h0, if_false, if_true]
  congr 1
  ext a
  rw [mem_image_pred _ _ h0, succ_mem_up]

theorem throw_pr (s : State) (x : ℕ) (hx : x ∈ s) : OMA.S_oeis_a084519.throw (pr s x) (x + 1) = some s := by
  have h0 := zero_mem_pr s x
  have h1 : x + 1 ∉ pr s x := by rw [succ_mem_pr]; simp
  simp only [OMA.S_oeis_a084519.throw, h0, if_true, h1, not_false_eq_true, and_true, Nat.succ_pos]
  congr 1
  ext a
  have h2 : 0 ∉ insert (x + 1) ((pr s x).erase 0) := by simp
  rw [mem_image_pred _ _ h2]
  simp only [Finset.mem_insert, Finset.mem_erase, succ_mem_pr]
  constructor
  · rintro (h | ⟨-, h, -⟩)
    · have : a = x := by omega
      rwa [this]
    · exact h
  · intro h
    by_cases hax : a = x
    · left; omega
    · right; exact ⟨by omega, h, hax⟩

theorem throw_eq_some (p s : State) (t : ℕ) (h : OMA.S_oeis_a084519.throw p t = some s) :
    (t = 0 ∧ p = up s) ∨ ∃ x ∈ s, t = x + 1 ∧ p = pr s x := by
  unfold OMA.S_oeis_a084519.throw at h
  by_cases h0 : 0 ∈ p
  · rw [if_pos h0] at h
    by_cases ht : 0 < t ∧ t ∉ p
    · rw [if_pos ht] at h
      have hs : s = (insert t (p.erase 0)).image Nat.pred := by
        injection h with h; exact h.symm
      have h2 : 0 ∉ insert t (p.erase 0) := by
        simp; omega
      have hmem : ∀ a, a ∈ s ↔ (a + 1 = t ∨ a + 1 ∈ p) := by
        intro a; rw [hs, mem_image_pred _ _ h2]; simp
      right
      refine ⟨t - 1, ?_, by omega, ?_⟩
      · rw [hmem]; left; omega
      · ext a
        cases a with
        | zero => simp [zero_mem_pr, h0]
        | succ j =>
          rw [succ_mem_pr, hmem]
          constructor
          · intro h; refine ⟨Or.inr h, ?_⟩
            intro hj; apply ht.2; have : j + 1 = t := by omega
            rwa [← this]
          · rintro ⟨h | h, hne⟩
            · omega
            · exact h
    · rw [if_neg ht] at h; cases h
  · rw [if_neg h0] at h
    by_cases ht : t = 0
    · rw [if_pos ht] at h
      have hs : s = p.image Nat.pred := by injection h with h; exact h.symm
      left
      refine ⟨ht, ?_⟩
      ext a
      cases a with
      | zero => simp [zero_notMem_up, h0]
      | succ j => rw [succ_mem_up, hs, mem_image_pred _ _ h0]
    · rw [if_neg ht] at h; cases h


theorem run_append (s : State) (l₁ l₂ : List ℕ) :
    run s (l₁ ++ l₂) = (run s l₁).bind fun s' => run s' l₂ := by
  induction l₁ generalizing s with
  | nil => simp [run]
  | cons t l ih =>
    simp only [List.cons_append, run]
    cases h : OMA.S_oeis_a084519.throw s t with
    | none => simp
    | some s' => simp [ih]

theorem run_concat (s : State) (l : List ℕ) (t : ℕ) :
    run s (l ++ [t]) = (run s l).bind fun s' => OMA.S_oeis_a084519.throw s' t := by
  rw [run_append]
  congr 1
  funext s'
  simp [run]

/-- the walks of length `n` from the ground state to `s`, built by reverse steps -/
noncomputable def L : ℕ → State → Finset (List ℕ)
  | 0, s => if s = ground then {[]} else ∅
  | n + 1, s => ((L n (up s)).image fun l => l ++ [0]) ∪
      s.biUnion fun x => (L n (pr s x)).image fun l => l ++ [x + 1]

theorem mem_L (n : ℕ) (s : State) (l : List ℕ) :
    l ∈ L n s ↔ l.length = n ∧ run ground l = some s := by
  induction n generalizing s l with
  | zero =>
    unfold L
    by_cases hs : s = ground
    · rw [if_pos hs]
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; simp [run, hs]
      · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
    · rw [if_neg hs]
      simp only [Finset.notMem_empty, false_iff, not_and]
      intro h
      rw [List.length_eq_zero_iff.mp h]
      simp only [run, Option.some.injEq]
      exact fun h' => hs h'.symm
  | succ n ih =>
    unfold L
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro (⟨l', hl', rfl⟩ | ⟨x, hx, l', hl', rfl⟩)
      · obtain ⟨h1, h2⟩ := (ih _ _).mp hl'
        refine ⟨by simp [h1], ?_⟩
        rw [run_concat, h2]; exact throw_up s
      · obtain ⟨h1, h2⟩ := (ih _ _).mp hl'
        refine ⟨by simp [h1], ?_⟩
        rw [run_concat, h2]; exact throw_pr s x hx
    · rintro ⟨hlen, hrun⟩
      have hne : l ≠ [] := by
        intro h; rw [h] at hlen; simp at hlen
      obtain ⟨l', t, rfl⟩ : ∃ l' t, l = l' ++ [t] :=
        ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      have hlen' : l'.length = n := by simpa using hlen
      rw [run_concat] at hrun
      cases hp : run ground l' with
      | none => rw [hp] at hrun; simp at hrun
      | some p =>
        rw [hp] at hrun
        simp only [Option.bind_some] at hrun
        rcases throw_eq_some p s t hrun with ⟨rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩
        · left; exact ⟨l', (ih _ _).mpr ⟨hlen', hp⟩, rfl⟩
        · right; exact ⟨x, hx, l', (ih _ _).mpr ⟨hlen', hp⟩, rfl⟩

theorem card_L_succ (n : ℕ) (s : State) :
    (L (n + 1) s).card = (L n (up s)).card + ∑ x ∈ s, (L n (pr s x)).card := by
  have hinj : ∀ t : ℕ, Function.Injective fun l : List ℕ => l ++ [t] := by
    intro t l₁ l₂ h
    exact List.append_cancel_right h
  rw [L, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (hinj 0),
    Finset.card_biUnion]
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.card_image_of_injective _ (hinj (x + 1))
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨l₁, -, rfl⟩ := h1
    obtain ⟨l₂, -, h⟩ := h2
    have := (List.append_inj' h rfl).2
    simp at this
    exact hxy this.symm
  · rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_image, Finset.mem_biUnion] at h1 h2
    obtain ⟨l₁, -, rfl⟩ := h1
    obtain ⟨x, -, l₂, -, h⟩ := h2
    have := (List.append_inj' h rfl).2
    simp at this


theorem card_up (s : State) : (up s).card = s.card := by
  unfold up
  exact Finset.card_image_of_injective _ Nat.succ_injective

theorem card_pr (s : State) (x : ℕ) (hx : x ∈ s) : (pr s x).card = s.card := by
  unfold pr
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Nat.succ_injective,
    Finset.card_erase_of_mem hx]
  have : 0 < s.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

/-- the beats `0, …, 2 - n` are all occupied -/
def R (n : ℕ) (s : State) : Prop := ∀ i, i < 3 - n → i ∈ s

theorem R_pr (n : ℕ) (hn : n ≤ 2) (s : State) (x : ℕ) :
    R n (pr s x) ↔ R (n + 1) s ∧ 2 - n ≤ x := by
  constructor
  · intro h
    have h1 : ∀ j, j < 2 - n → j ∈ s ∧ j ≠ x := by
      intro j hj
      have := h (j + 1) (by omega)
      rwa [succ_mem_pr] at this
    refine ⟨fun i hi => (h1 i (by omega)).1, ?_⟩
    by_contra hx
    exact (h1 x (by omega)).2 rfl
  · rintro ⟨h, hx⟩ i hi
    cases i with
    | zero => exact zero_mem_pr s x
    | succ j =>
      rw [succ_mem_pr]
      exact ⟨h j (by omega), by omega⟩

theorem card_filter_ge (n : ℕ) (hn : n ≤ 2) (s : State) (hs : s.card = 3) (h : R (n + 1) s) :
    (s.filter fun x => 2 - n ≤ x).card = n + 1 := by
  have h1 : s.filter (fun x => ¬ (2 - n ≤ x)) = Finset.range (2 - n) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, not_le]
    exact ⟨fun h' => h'.2, fun h' => ⟨h x (by omega), h'⟩⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := s) (fun x => 2 - n ≤ x)
  rw [h1, Finset.card_range, hs] at h2
  omega

open Classical in
theorem card_L_small (n : ℕ) (hn : n ≤ 3) (s : State) (hs : s.card = 3) :
    (L n s).card = if R n s then n.factorial else 0 := by
  induction n generalizing s with
  | zero =>
    have hiff : s = ground ↔ R 0 s := by
      constructor
      · rintro rfl i hi
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [ground]
      · intro h
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro i hi
          simp only [ground, Finset.mem_insert, Finset.mem_singleton] at hi
          exact h i (by omega)
        · rw [hs]; decide
    unfold L
    by_cases h : s = ground
    · rw [if_pos h, if_pos (hiff.mp h)]; simp
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; simp
  | succ n ih =>
    have hn2 : n ≤ 2 := by omega
    rw [card_L_succ, ih (by omega) _ (by rw [card_up, hs])]
    have hup : ¬ R n (up s) := fun h => zero_notMem_up s (h 0 (by omega))
    rw [if_neg hup, zero_add]
    have hsum : ∑ x ∈ s, (L n (pr s x)).card
        = ∑ x ∈ s, if (R (n + 1) s ∧ 2 - n ≤ x) then n.factorial else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ih (by omega) _ (by rw [card_pr s x hx, hs])]
      simp only [R_pr n hn2 s x]
    rw [hsum]
    by_cases hR : R (n + 1) s
    · rw [if_pos hR]
      simp only [hR, true_and]
      rw [← Finset.sum_filter, Finset.sum_const, card_filter_ge n hn2 s hs hR, smul_eq_mul,
        Nat.factorial_succ]
    · rw [if_neg hR]
      simp [hR]

theorem card_L_large (n : ℕ) (hn : 3 ≤ n) (s : State) (hs : s.card = 3) :
    (L n s).card = 6 * 4 ^ (n - 3) := by
  induction n, hn using Nat.le_induction generalizing s with
  | base =>
    have hR : R 3 s := fun i hi => by omega
    rw [card_L_small 3 le_rfl s hs, if_pos hR]
    rfl
  | succ n hn ih =>
    rw [card_L_succ, ih _ (by rw [card_up, hs])]
    have hsum : ∑ x ∈ s, (L n (pr s x)).card = ∑ x ∈ s, 6 * 4 ^ (n - 3) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact ih _ (by rw [card_pr s x hx, hs])
    rw [hsum, Finset.sum_const, hs, smul_eq_mul]
    have : n + 1 - 3 = (n - 3) + 1 := by omega
    rw [this, pow_succ]
    ring

/-- the number of ground-state sequences of period `n` (A084509) -/
noncomputable def g (n : ℕ) : ℕ := (L n ground).card

theorem card_ground : ground.card = 3 := by decide

theorem g_zero : g 0 = 1 := by
  unfold g; rw [card_L_small 0 (by omega) _ card_ground, if_pos]
  · rfl
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [ground]

theorem g_one : g 1 = 1 := by
  unfold g; rw [card_L_small 1 (by omega) _ card_ground, if_pos]
  · rfl
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [ground]

theorem g_two : g 2 = 2 := by
  unfold g; rw [card_L_small 2 (by omega) _ card_ground, if_pos]
  · rfl
  · intro i hi
    have : i = 0 := by omega
    subst this; simp [ground]

theorem g_large (n : ℕ) (hn : 3 ≤ n) : g n = 6 * 4 ^ (n - 3) :=
  card_L_large n hn _ card_ground


/-- the indecomposable ground-state sequences of period `n`, as a finset -/
noncomputable def Ind (n : ℕ) : Finset (List ℕ) :=
  @Finset.filter _ IsIndecomposable (Classical.decPred _) (L n ground)

theorem mem_Ind (n : ℕ) (l : List ℕ) : l ∈ Ind n ↔ l.length = n ∧ IsIndecomposable l := by
  unfold Ind
  rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_L]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.1⟩, h2⟩

theorem a_eq (n : ℕ) : a n = (Ind n).card := by
  unfold a
  rw [← Set.ncard_coe_finset]
  congr 1
  ext l
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_Ind]

theorem L_ground_eq (n : ℕ) (hn : 1 ≤ n) :
    L n ground = (Finset.Icc 1 n).biUnion fun m =>
      ((Ind m) ×ˢ (L (n - m) ground)).image fun p => p.1 ++ p.2 := by
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · intro hl
    obtain ⟨hlen, hrun⟩ := (mem_L _ _ _).mp hl
    have hex : ∃ k, 1 ≤ k ∧ k ≤ n ∧ IsGroundLoop (l.take k) := by
      refine ⟨n, hn, le_rfl, ?_⟩
      rw [← hlen, List.take_length]; exact hrun
    classical
    let m := Nat.find hex
    have hm : 1 ≤ m ∧ m ≤ n ∧ IsGroundLoop (l.take m) := Nat.find_spec hex
    have hmin : ∀ k, k < m → ¬ (1 ≤ k ∧ k ≤ n ∧ IsGroundLoop (l.take k)) :=
      fun k hk => Nat.find_min hex hk
    refine ⟨m, ⟨hm.1, hm.2.1⟩, l.take m, l.drop m, ⟨?_, ?_⟩, List.take_append_drop m l⟩
    · rw [mem_Ind]
      refine ⟨by rw [List.length_take]; omega, hm.2.2, ?_⟩
      intro u v huv hu hv hloop
      have hulen : u.length < m := by
        have h1 : (l.take m).length = u.length + v.length := by rw [huv, List.length_append]
        have h2 : (l.take m).length = m := by rw [List.length_take]; omega
        have h3 : 0 < v.length := List.length_pos_iff.mpr hv
        omega
      have hupos : 1 ≤ u.length := List.length_pos_iff.mpr hu
      have htake : l.take u.length = u := by
        have h1 : l = u ++ (v ++ l.drop m) := by
          rw [← List.append_assoc, ← huv, List.take_append_drop]
        conv_lhs => rw [h1]
        exact List.take_left
      exact hmin u.length hulen ⟨hupos, by omega, by rw [htake]; exact hloop⟩
    · rw [mem_L]
      refine ⟨by rw [List.length_drop]; omega, ?_⟩
      have h1 : run ground (l.take m ++ l.drop m) = some ground := by
        rw [List.take_append_drop]; exact hrun
      rw [run_append] at h1
      have h2 : run ground (l.take m) = some ground := hm.2.2
      rw [h2] at h1
      simpa using h1
  · rintro ⟨m, ⟨hm1, hm2⟩, l₁, l₂, ⟨h1, h2⟩, rfl⟩
    obtain ⟨hlen1, hind⟩ := (mem_Ind _ _).mp h1
    obtain ⟨hlen2, hrun2⟩ := (mem_L _ _ _).mp h2
    rw [mem_L]
    refine ⟨by rw [List.length_append]; omega, ?_⟩
    rw [run_append]
    have : run ground l₁ = some ground := hind.1
    rw [this]
    simpa using hrun2

theorem conv (n : ℕ) (hn : 1 ≤ n) :
    g n = ∑ m ∈ Finset.Icc 1 n, (Ind m).card * g (n - m) := by
  unfold g
  rw [L_ground_eq n hn, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro m _
    rw [Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at huv huv'
    have hl : u.length = u'.length := by
      rw [((mem_Ind _ _).mp huv.1).1, ((mem_Ind _ _).mp huv'.1).1]
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    exact Prod.ext h1 h2
  · have key : ∀ m m' : ℕ, 1 ≤ m → m < m' → ∀ u v u' v' : List ℕ, u ∈ Ind m → u' ∈ Ind m' →
        u ++ v = u' ++ v' → False := by
      intro m m' hm1 hlt u v u' v' hu hu' h
      obtain ⟨hlen, hind⟩ := (mem_Ind _ _).mp hu
      obtain ⟨hlen', hind'⟩ := (mem_Ind _ _).mp hu'
      have hpre : u' = u ++ (u'.drop m) := by
        have h1 : (u ++ v).take m = u := by rw [← hlen]; exact List.take_left
        have h2 : (u' ++ v').take m = u'.take m := by
          rw [List.take_append_of_le_length (by omega)]
        rw [h] at h1
        rw [h2] at h1
        conv_lhs => rw [← List.take_append_drop m u']
        rw [h1]
      have hne : u ≠ [] := by
        intro h0
        rw [h0] at hlen
        simp at hlen
        omega
      have hne2 : u'.drop m ≠ [] := by
        intro h0
        have : (u'.drop m).length = m' - m := by rw [List.length_drop, hlen']
        rw [h0] at this
        simp at this
        omega
      exact hind'.2 u (u'.drop m) hpre hne hne2 hind.1
    intro m hm m' hm' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at h1 h2
    obtain ⟨u, v, ⟨hu, -⟩, rfl⟩ := h1
    obtain ⟨u', v', ⟨hu', -⟩, h⟩ := h2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact key m m' (Finset.mem_Icc.mp hm).1 hlt u v u' v' hu hu' h.symm
    · exact key m' m (Finset.mem_Icc.mp hm').1 hlt u' v' u v hu' hu h


theorem g_three : g 3 = 6 := by rw [g_large 3 le_rfl]; norm_num

theorem g_succ (n : ℕ) (hn : 3 ≤ n) : g (n + 1) = 4 * g n := by
  rw [g_large (n + 1) (by omega), g_large n hn]
  have : n + 1 - 3 = (n - 3) + 1 := by omega
  rw [this, pow_succ]; ring

theorem ind_one : (Ind 1).card = 1 := by
  have h := conv 1 le_rfl
  rw [Finset.Icc_self, Finset.sum_singleton, g_one, Nat.sub_self, g_zero] at h
  omega

theorem ind_two : (Ind 2).card = 1 := by
  have h := conv 2 (by omega)
  rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self,
    Finset.sum_singleton] at h
  simp only [show 1 + 1 - 1 = 1 from rfl, show 1 + 1 - (1 + 1) = 0 from rfl, g_one, g_zero,
    show (1 : ℕ) + 1 = 2 from rfl, g_two, ind_one] at h
  omega

theorem ind_three : (Ind 3).card = 3 := by
  have h := conv 3 (by omega)
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton] at h
  simp only [show 1 + 1 + 1 - 1 = 2 from rfl, show 1 + 1 + 1 - (1 + 1) = 1 from rfl,
    show 1 + 1 + 1 - (1 + 1 + 1) = 0 from rfl, g_one, g_zero, show (1 : ℕ) + 1 = 2 from rfl,
    show (2 : ℕ) + 1 = 3 from rfl, g_two, g_three, ind_one, ind_two] at h
  omega

theorem ind_rec (k : ℕ) :
    (Ind (k + 4)).card = 3 * (Ind (k + 3)).card + 2 * (Ind (k + 2)).card + 2 * (Ind (k + 1)).card := by
  have h4 := conv (k + 4) (by omega)
  have h3 := conv (k + 3) (by omega)
  rw [show k + 4 = k + 1 + 1 + 1 + 1 from rfl, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega)] at h4
  rw [show k + 3 = k + 1 + 1 + 1 from rfl, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)] at h3
  have hS : ∑ m ∈ Finset.Icc 1 k, (Ind m).card * g (k + 1 + 1 + 1 + 1 - m)
      = 4 * ∑ m ∈ Finset.Icc 1 k, (Ind m).card * g (k + 1 + 1 + 1 - m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    have : k + 1 + 1 + 1 + 1 - m = (k + 1 + 1 + 1 - m) + 1 := by omega
    rw [this, g_succ _ (by omega)]
    ring
  rw [hS] at h4
  have e1 : k + 1 + 1 + 1 + 1 - (k + 1) = 3 := by omega
  have e2 : k + 1 + 1 + 1 + 1 - (k + 1 + 1) = 2 := by omega
  have e3 : k + 1 + 1 + 1 + 1 - (k + 1 + 1 + 1) = 1 := by omega
  have e4 : k + 1 + 1 + 1 + 1 - (k + 1 + 1 + 1 + 1) = 0 := by omega
  have f1 : k + 1 + 1 + 1 - (k + 1) = 2 := by omega
  have f2 : k + 1 + 1 + 1 - (k + 1 + 1) = 1 := by omega
  have f3 : k + 1 + 1 + 1 - (k + 1 + 1 + 1) = 0 := by omega
  rw [e1, e2, e3, e4, g_three, g_two, g_one, g_zero] at h4
  rw [f1, f2, f3, g_two, g_one, g_zero] at h3
  have h5 : g (k + 1 + 1 + 1 + 1) = 4 * g (k + 1 + 1 + 1) := g_succ _ (by omega)
  rw [h5, h3] at h4
  have t1 : (Ind (k + 2 + 1)).card = (Ind (k + 3)).card := rfl
  have t2 : (Ind (k + 3 + 1)).card = (Ind (k + 4)).card := rfl
  have t3 : (Ind (k + 1 + 1)).card = (Ind (k + 2)).card := rfl
  rw [t1, t2, t3] at h4
  omega

theorem part1 : a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 3 ∧
      ∀ n : ℕ, 4 ≤ n → a n = 3 * a (n - 1) + 2 * a (n - 2) + 2 * a (n - 3) := by
  refine ⟨by rw [a_eq, ind_one], by rw [a_eq, ind_two], by rw [a_eq, ind_three], ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [a_eq, a_eq, a_eq, a_eq, show k + 4 - 1 = k + 3 from rfl, show k + 4 - 2 = k + 2 from rfl,
    show k + 4 - 3 = k + 1 from rfl]
  exact ind_rec k


theorem mul_lt_of_lt {x y u v : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x < u) (hy : y < v) :
    x * y < u * v := mul_lt_mul'' hx hy hx0 hy0

theorem sq_lt_quarter (x : ℝ) (h : x ^ 2 < 1 / 4) : -(1 / 2) < x ∧ x < 1 / 2 := by
  constructor <;> nlinarith

theorem B_bounds (B : ℝ) (hB : 0 < B) (hc : B ^ 3 - 3 * B ^ 2 - 2 * B - 2 = 0) :
    368 / 100 < B ∧ B < 369 / 100 := by
  constructor
  · by_contra h
    push Not at h
    rcases le_or_gt B 3 with h3 | h3
    · nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr h3)]
    · have hq : 0 ≤ B ^ 2 + (368 / 100) * B + (368 / 100) ^ 2 - 3 * B - 3 * (368 / 100) - 2 := by
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hq]
  · by_contra h
    push Not at h
    have hq : 0 ≤ B ^ 2 + (369 / 100) * B + (369 / 100) ^ 2 - 3 * B - 3 * (369 / 100) - 2 := by
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hq]

theorem A_eq (A B : ℝ) (hB : 0 < B) (hc : B ^ 3 - 3 * B ^ 2 - 2 * B - 2 = 0)
    (hA : 0 < A) (hPA : 118 * A ^ 3 + 118 * A ^ 2 + 35 * A - 3 = 0) :
    A * (B * (3 * B ^ 2 + 4 * B + 6)) = B ^ 2 + 2 := by
  have hD : 0 < B * (3 * B ^ 2 + 4 * B + 6) := by positivity
  have hN : 0 < B ^ 2 + 2 := by positivity
  have hK : 0 < 118 * ((A * (B * (3 * B ^ 2 + 4 * B + 6))) ^ 2
      + A * (B * (3 * B ^ 2 + 4 * B + 6)) * (B ^ 2 + 2) + (B ^ 2 + 2) ^ 2)
      + 118 * (B * (3 * B ^ 2 + 4 * B + 6)) * (A * (B * (3 * B ^ 2 + 4 * B + 6)) + (B ^ 2 + 2))
      + 35 * (B * (3 * B ^ 2 + 4 * B + 6)) ^ 2 := by positivity
  have hprod : (A * (B * (3 * B ^ 2 + 4 * B + 6)) - (B ^ 2 + 2)) *
      (118 * ((A * (B * (3 * B ^ 2 + 4 * B + 6))) ^ 2
      + A * (B * (3 * B ^ 2 + 4 * B + 6)) * (B ^ 2 + 2) + (B ^ 2 + 2) ^ 2)
      + 118 * (B * (3 * B ^ 2 + 4 * B + 6)) * (A * (B * (3 * B ^ 2 + 4 * B + 6)) + (B ^ 2 + 2))
      + 35 * (B * (3 * B ^ 2 + 4 * B + 6)) ^ 2) = 0 := by
    linear_combination (B * (3 * B ^ 2 + 4 * B + 6)) ^ 3 * hPA
      - (-81 * B ^ 6 - 252 * B ^ 5 - 642 * B ^ 4 - 1040 * B ^ 3 - 1260 * B ^ 2 - 944 * B - 472) * hc
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · exact absurd h hK.ne'

set_option maxHeartbeats 4000000 in
theorem part2 (A B : ℝ) (hB : 0 < B) (hc : B ^ 3 - 3 * B ^ 2 - 2 * B - 2 = 0)
    (hA : 0 < A) (hPA : 118 * A ^ 3 + 118 * A ^ 2 + 35 * A - 3 = 0) :
    ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = ⌊A * B ^ n + 1 / 2⌋ := by
  obtain ⟨hB1, hB2⟩ := B_bounds B hB hc
  have hAD := A_eq A B hB hc hA hPA
  obtain ⟨ha1, ha2, ha3, harec⟩ := part1
  -- the constants p = B - 3 and q = B^2 - 3B - 2 = 2 / B
  have hqB : (B ^ 2 - 3 * B - 2) * B = 2 := by linear_combination hc
  have hq0 : 0 < B ^ 2 - 3 * B - 2 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.mpr h) hB.le]
  have hq1 : 5420 / 10000 < B ^ 2 - 3 * B - 2 := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_of_lt hq0.le hB.le (lt_of_le_of_lt h (by norm_num : (5420 / 10000 : ℝ) < 54201 / 100000)) hB2]
  have hq2 : B ^ 2 - 3 * B - 2 < 5435 / 10000 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul h hB1.le (by norm_num) hq0.le]
  -- u = A B and v = A B^2
  have hu : A * B * (3 * B ^ 2 + 4 * B + 6) = B ^ 2 + 2 := by linear_combination hAD
  have hD' : 0 < 3 * B ^ 2 + 4 * B + 6 := by positivity
  have hu1 : 2522 / 10000 < A * B := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h hD'.le, mul_pos (sub_pos.mpr hB1) (sub_pos.mpr hB2)]
  have hu2 : A * B < 2546 / 10000 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h hD'.le, mul_pos (sub_pos.mpr hB1) (sub_pos.mpr hB2)]
  have hu0 : 0 < A * B := by positivity
  have hv1 : 9281 / 10000 < A * B ^ 2 := by
    have := mul_lt_of_lt (by norm_num) (by norm_num) hu1 hB1
    nlinarith
  have hv2 : A * B ^ 2 < 9395 / 10000 := by
    have := mul_lt_of_lt hu0.le hB.le hu2 hB2
    nlinarith
  -- the error sequence
  set e : ℕ → ℝ := fun n => (a n : ℝ) - A * B ^ n with he
  have he1 : e 1 = 1 - A * B := by simp only [he, ha1]; push_cast; ring
  have he2 : e 2 = 1 - A * B ^ 2 := by simp only [he, ha2]; push_cast; ring
  have he3 : e 3 = 3 - A * B ^ 3 := by simp only [he, ha3]; push_cast; ring
  have hrec3 : ∀ n : ℕ, 1 ≤ n → e (n + 3) = 3 * e (n + 2) + 2 * e (n + 1) + 2 * e n := by
    intro n hn
    have h := harec (n + 3) (by omega)
    rw [show n + 3 - 1 = n + 2 from rfl, show n + 3 - 2 = n + 1 from rfl,
      show n + 3 - 3 = n from rfl] at h
    have h' : (a (n + 3) : ℝ) = 3 * a (n + 2) + 2 * a (n + 1) + 2 * a n := by exact_mod_cast h
    simp only [he]
    linear_combination h' - A * B ^ n * hc
  have hd : ∀ n : ℕ, 1 ≤ n → e (n + 2) + (B - 3) * e (n + 1) + (B ^ 2 - 3 * B - 2) * e n = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h : B * (e 3 + (B - 3) * e 2 + (B ^ 2 - 3 * B - 2) * e 1) = 0 := by
        rw [he1, he2, he3]
        linear_combination (-1 : ℝ) * hAD + (1 - 3 * A * B) * hc
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hB.ne'
      · exact h
    | succ n hn ih =>
      have h3 := hrec3 n hn
      have : e (n + 1 + 2) = e (n + 3) := rfl
      rw [this]
      have h : e (n + 3) + (B - 3) * e (n + 2) + (B ^ 2 - 3 * B - 2) * e (n + 1)
          = B * (e (n + 2) + (B - 3) * e (n + 1) + (B ^ 2 - 3 * B - 2) * e n) := by
        linear_combination h3 - e n * hc
      rw [show n + 1 + 1 = n + 2 from rfl, h, ih, mul_zero]
  -- the quadratic form
  set Q : ℕ → ℝ := fun n => e (n + 1) ^ 2 + (B - 3) * e (n + 1) * e n + (B ^ 2 - 3 * B - 2) * e n ^ 2
    with hQ
  have hpd : (B - 3) ^ 2 < 4 * (B ^ 2 - 3 * B - 2) := by nlinarith
  have hQstep : ∀ n : ℕ, 1 ≤ n → Q (n + 1) = (B ^ 2 - 3 * B - 2) * Q n := by
    intro n hn
    simp only [hQ]
    linear_combination (e (n + 2) - (B ^ 2 - 3 * B - 2) * e n) * hd n hn
  have hQnn : ∀ n : ℕ, 0 ≤ Q n := by
    intro n
    simp only [hQ]
    nlinarith [sq_nonneg (e (n + 1) + (B - 3) * e n / 2), sq_nonneg (e n)]
  have hQle : ∀ n : ℕ, 1 ≤ n → Q n ≤ Q 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      rw [hQstep n hn]
      nlinarith [hQnn n]
  have hbd : ∀ n : ℕ, (4 * (B ^ 2 - 3 * B - 2) - (B - 3) ^ 2) * e (n + 1) ^ 2
      ≤ 4 * (B ^ 2 - 3 * B - 2) * Q n := by
    intro n
    simp only [hQ]
    nlinarith [sq_nonneg (2 * (B ^ 2 - 3 * B - 2) * e n + (B - 3) * e (n + 1))]
  -- numerical bound on Q 1
  have hQ1 : Q 1 < 3463 / 10000 := by
    simp only [hQ]
    rw [he1, he2]
    have x1 : 0 < 1 - A * B ^ 2 := by linarith
    have x2 : 1 - A * B ^ 2 < 719 / 10000 := by linarith
    have y1 : 0 < 1 - A * B := by linarith
    have y2 : 1 - A * B < 7478 / 10000 := by linarith
    have t1 : (1 - A * B ^ 2) ^ 2 < (719 / 10000) * (719 / 10000) := by
      rw [sq]; exact mul_lt_of_lt x1.le x1.le x2 x2
    have t2a : (B - 3) * (1 - A * B ^ 2) < (69 / 100) * (719 / 10000) :=
      mul_lt_of_lt (by linarith) x1.le (by linarith) x2
    have t2 : (B - 3) * (1 - A * B ^ 2) * (1 - A * B) < (69 / 100) * (719 / 10000) * (7478 / 10000) :=
      mul_lt_of_lt (by nlinarith) y1.le t2a y2
    have t3a : (1 - A * B) ^ 2 < (7478 / 10000) * (7478 / 10000) := by
      rw [sq]; exact mul_lt_of_lt y1.le y1.le y2 y2
    have t3 : (B ^ 2 - 3 * B - 2) * (1 - A * B) ^ 2 < (5435 / 10000) * ((7478 / 10000) * (7478 / 10000)) :=
      mul_lt_of_lt hq0.le (sq_nonneg _) hq2 t3a
    norm_num at t1 t2 t3 ⊢
    linarith
  have hsmall : ∀ n : ℕ, 3 ≤ n → e n ^ 2 < 1 / 4 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 + 1 := ⟨n - 3, by omega⟩
    have h1 := hbd (m + 2)
    have h2 : Q (m + 2) = (B ^ 2 - 3 * B - 2) * Q (m + 1) := hQstep (m + 1) (by omega)
    have h3 := hQle (m + 1) (by omega)
    have h4 : (B ^ 2 - 3 * B - 2) * Q (m + 1) ≤ (5435 / 10000) * (3463 / 10000) :=
      mul_le_mul hq2.le (h3.trans hQ1.le) (hQnn _) (by norm_num)
    have h5 : 4 * (B ^ 2 - 3 * B - 2) * Q (m + 2) ≤ 4 * (5435 / 10000) * ((5435 / 10000) * (3463 / 10000)) := by
      rw [h2]
      have := mul_le_mul hq2.le h4 (mul_nonneg hq0.le (hQnn _)) (by norm_num)
      linarith
    have hp2 : (B - 3) ^ 2 < (69 / 100) * (69 / 100) := by
      rw [sq]; exact mul_lt_of_lt (by linarith) (by linarith) (by linarith) (by linarith)
    have h6 : (16919 / 10000 : ℝ) < 4 * (B ^ 2 - 3 * B - 2) - (B - 3) ^ 2 := by
      norm_num at hp2 ⊢
      linarith
    have h6' : (0 : ℝ) ≤ 4 * (B ^ 2 - 3 * B - 2) - (B - 3) ^ 2 :=
      le_of_lt (lt_trans (by norm_num) h6)
    by_contra hcon
    push Not at hcon
    have h7 : (16919 / 10000 : ℝ) * (1 / 4) ≤ (4 * (B ^ 2 - 3 * B - 2) - (B - 3) ^ 2) * e (m + 2 + 1) ^ 2 :=
      mul_le_mul h6.le hcon (by norm_num) h6'
    norm_num at h5 h7
    linarith
  have hall : ∀ n : ℕ, 2 ≤ n → e n ^ 2 < 1 / 4 := by
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with h | h
    · rw [← h, he2]
      have x1 : 0 < 1 - A * B ^ 2 := by linarith
      have x2 : 1 - A * B ^ 2 < 719 / 10000 := by linarith
      have x3 : (1 - A * B ^ 2) ^ 2 < (719 / 10000) * (719 / 10000) := by
        rw [sq]; exact mul_lt_of_lt x1.le x1.le x2 x2
      norm_num at x3 ⊢
      linarith
    · exact hsmall n h
  intro n hn
  have h := hall n hn
  obtain ⟨hlo, hhi⟩ := sq_lt_quarter (e n) h
  symm
  rw [Int.floor_eq_iff]
  simp only [he] at hlo hhi
  push_cast
  constructor <;> linarith

theorem solution_main :
    (a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 3 ∧
      ∀ n : ℕ, 4 ≤ n → a n = 3 * a (n - 1) + 2 * a (n - 2) + 2 * a (n - 3)) ∧
    ∀ A B : ℝ, 0 < B → B ^ 3 - 3 * B ^ 2 - 2 * B - 2 = 0 →
      0 < A → 118 * A ^ 3 + 118 * A ^ 2 + 35 * A - 3 = 0 →
      ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = ⌊A * B ^ n + 1 / 2⌋ :=
  ⟨part1, fun A B hB hc hA hPA => part2 A B hB hc hA hPA⟩

end OMAJuggling


theorem OMA.solution : type_of% @OMA.S_oeis_a084519.main := OMAJuggling.solution_main
