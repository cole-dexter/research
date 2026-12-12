import OMAStatements.S_mo_227370

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex
open OMA.S_mo_227370

private lemma oddWalk (G : SimpleGraph ℕ) (S : Finset ℕ) (h : ¬ Col G S 2) :
    ∃ (v : ℕ) (l : List ℕ), Even l.length ∧ (∀ x ∈ v :: l, x ∈ S) ∧
      ((v :: l) ++ [v]).IsChain G.Adj := by
  let H := G.induce (S : Set ℕ)
  have hn : ¬ H.Colorable 2 := by
    rintro ⟨f⟩
    apply h
    refine ⟨fun x => if hx : x ∈ S then (f ⟨x, hx⟩).val else 0, ?_, ?_⟩
    · intro x hx
      simp only [dif_pos hx]
      exact (f ⟨x, hx⟩).isLt
    · intro x hx y hy hxy heq
      simp only [dif_pos hx, dif_pos hy] at heq
      exact f.valid (show H.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) (Fin.ext heq)
  rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hn
  obtain ⟨v, hv⟩ := not_forall.mp hn
  obtain ⟨p, hp⟩ := not_forall.mp hv
  cases p with
  | nil => simp at hp
  | cons hab q =>
    refine ⟨v.val, q.support.dropLast.map Subtype.val, ?_, ?_, ?_⟩
    · simpa [Nat.even_add_one] using hp
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact v.property
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        exact u.property
    · have ht : q.support.dropLast ++ [v] = q.support := by
        simp
      have hc : ((v :: q.support).map Subtype.val).IsChain G.Adj :=
        (List.isChain_map _).mpr (q.cons hab).isChain_adj_support
      rw [← ht] at hc
      simpa only [List.map_cons, List.map_append, List.map_nil, List.cons_append] using hc

private lemma splitRepeated (l : List ℕ) (h : ¬ l.Nodup) :
    ∃ (a b c : List ℕ) (x : ℕ), l = a ++ x :: (b ++ x :: c) := by
  induction l with
  | nil => simp at h
  | cons v l ih =>
    by_cases hv : v ∈ l
    · obtain ⟨b, c, rfl⟩ := List.append_of_mem hv
      exact ⟨[], b, c, v, rfl⟩
    · obtain ⟨a, b, c, x, rfl⟩ := ih (fun hl => h (List.nodup_cons.mpr ⟨hv, hl⟩))
      exact ⟨v :: a, b, c, x, rfl⟩

-- A repeated vertex splits a closed odd walk into two shorter closed
-- walks. Exactly one has odd length, so the process reaches a simple cycle.
private lemma extractRoot (G : SimpleGraph ℕ) (S : Finset ℕ) (v : ℕ) (l : List ℕ)
    (he : Even l.length) (hs : ∀ x ∈ v :: l, x ∈ S)
    (hc : ((v :: l) ++ [v]).IsChain G.Adj) : ∃ u ∈ S, Root G S u := by
  induction l using WellFounded.induction (measure List.length).wf generalizing v with
  | h l ih =>
  by_cases h : (v :: l).Nodup
  · cases l with
    | nil => exact ((List.isChain_pair.mp hc).ne rfl).elim
    | cons u l =>
      cases l using List.reverseRecOn with
      | nil => simp at he
      | append_singleton t w =>
        refine ⟨v, hs v (by simp), u, w, t, ?_, h, hs, hc⟩
        simp only [List.length_cons, List.length_append, List.length_nil,
          Nat.even_iff] at he ⊢
        omega
  rw [Nat.even_iff] at he
  obtain ⟨a, b, c, x, hsplit⟩ := splitRepeated _ h
  cases a with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hsplit
    obtain ⟨rfl,rfl⟩ := hsplit
    simp only [List.cons_append, List.append_assoc] at hc
    obtain ⟨h₁,h₂⟩ := List.isChain_cons_split.mp hc
    simp only [List.length_append, List.length_cons] at he
    by_cases hb : Even b.length
    · exact ih b (by change b.length < _; simp) v hb
        (by simp only [List.forall_mem_cons, List.forall_mem_append] at hs ⊢; tauto) h₁
    · rw [Nat.even_iff] at hb
      exact ih c (by change c.length < _; simp; omega) v (by rw [Nat.even_iff]; omega)
        (by simp only [List.forall_mem_cons, List.forall_mem_append] at hs ⊢; tauto) h₂
  | cons y a =>
    simp only [List.cons_append, List.cons.injEq] at hsplit
    obtain ⟨rfl,rfl⟩ := hsplit
    simp only [List.cons_append, List.append_assoc] at hc
    obtain ⟨hpre,hrest⟩ := List.isChain_cons_split.mp hc
    obtain ⟨h₁,hpost⟩ := List.isChain_cons_split.mp hrest
    simp only [List.length_append, List.length_cons] at he
    by_cases hb : Even b.length
    · exact ih b (by change b.length < _; simp; omega) x hb
        (by simp only [List.forall_mem_cons, List.forall_mem_append] at hs ⊢; tauto) h₁
    · rw [Nat.even_iff] at hb
      refine ih (a ++ x :: c) (by change (a ++ x :: c).length < _; simp) v ?_ ?_ ?_
      · simp only [Nat.even_iff, List.length_append, List.length_cons]
        omega
      · simp only [List.forall_mem_cons, List.forall_mem_append] at hs ⊢
        tauto
      · simp only [List.cons_append, List.append_assoc]
        exact List.isChain_cons_split.mpr ⟨hpre,hpost⟩

private lemma runCorrect (G : SimpleGraph ℕ) (S : Finset ℕ) (c : ℕ)
    (h : Run G S c) : Col G S c := by
  induction h with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | @round S T k c _ _ _ hopt _ _ ih =>
    obtain ⟨f, hf, hf'⟩ := hopt.1
    obtain ⟨g, hg, hg'⟩ := ih
    refine ⟨fun x => if x ∈ T then f x else k + g x, ?_, ?_⟩
    · intro x hx
      dsimp
      split
      · exact (hf x ‹x ∈ T›).trans_le (Nat.le_add_right k c)
      · exact Nat.add_lt_add_left (hg x (Finset.mem_sdiff.mpr ⟨hx, ‹x ∉ T›⟩)) k
    · intro x hx y hy hxy
      dsimp
      split_ifs with hxt hyt hyt
      · exact hf' x hxt y hyt hxy
      · have := hf x hxt
        omega
      · have := hf y hyt
        omega
      · exact fun he => hg' x (Finset.mem_sdiff.mpr ⟨hx, hxt⟩) y
          (Finset.mem_sdiff.mpr ⟨hy, hyt⟩) hxy (Nat.add_left_cancel he)

private lemma peelExists (G : SimpleGraph ℕ) (S : Finset ℕ)
    (hodd : ∀ T : Finset ℕ, ¬ Col G T 2 → ∃ v ∈ T, Root G T v)
    (hne : S.Nonempty) :
    ∃ T : Finset ℕ, T.Nonempty ∧ T ⊆ S ∧ Peel G S T ∧ Col G T 2 := by
  by_cases htwo : Col G S 2
  · exact ⟨S, hne, Finset.Subset.refl _, Peel.stop _, htwo⟩
  obtain ⟨v, hv, hroot⟩ := hodd S htwo
  have hne' : (S.erase v).Nonempty := by
    obtain ⟨u, w, l, _, hn, hs, _⟩ := hroot
    have hnevu : v ≠ u := fun he => (List.nodup_cons.mp hn).1 (by simp [he])
    exact ⟨u, Finset.mem_erase.mpr ⟨hnevu.symm, hs u (by simp)⟩⟩
  obtain ⟨T, ht, hsub, hpeel, hc⟩ := peelExists G (S.erase v) hodd hne'
  exact ⟨T, ht, hsub.trans (Finset.erase_subset _ _), Peel.step hv hroot hpeel, hc⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hv

private lemma runExists (G : SimpleGraph ℕ) (S : Finset ℕ)
    (hodd : ∀ T : Finset ℕ, ¬ Col G T 2 → ∃ v ∈ T, Root G T v) :
    ∃ c, Run G S c := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, Run.nil⟩
  obtain ⟨T, ht, hsub, hpeel, hc⟩ := peelExists G S hodd hs
  have hex : ∃ k, Col G T k := ⟨2, hc⟩
  have hopt : Opt G T (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ hj => Nat.find_min' hex hj⟩
  obtain ⟨c, hr⟩ := runExists G (S \ T) hodd
  exact ⟨_, Run.round ht hsub hpeel hopt (Nat.find_min' hex hc) hr⟩
termination_by S.card
decreasing_by exact Finset.card_lt_card (Finset.sdiff_ssubset hsub ht)

private lemma runBound : ∀ (G : SimpleGraph ℕ) (S : Finset ℕ) (c : ℕ),
    Run G S c → c ≤ S.card := by
  intro G S c h
  induction h with
  | nil => simp
  | @round S T k c hne hsub _ hopt hk _ ih =>
    have hsize : k ≤ T.card := by
      by_cases hsmall : T.card ≤ 1
      · have hcol : Col G T 1 := by
          refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, ?_⟩
          intro x hx y hy hxy
          exact (hxy.ne (Finset.card_le_one.mp hsmall x hx y hy)).elim
        have := hopt.2 1 hcol
        have := Finset.card_pos.mpr hne
        omega
      · omega
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega

private lemma chainParity {G : SimpleGraph ℕ} {S : Finset ℕ}
    (f : ℕ → ℕ) (hf : ∀ x ∈ S, f x < 2)
    (hp : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y)
    (l : List ℕ) (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S)
    (hl : ∀ x ∈ l, x ∈ S) (hc : (a :: (l ++ [b])).IsChain G.Adj) :
    f a = f b ↔ l.length % 2 = 1 := by
  induction l generalizing a with
  | nil =>
    have hab := hp a ha b hb (List.isChain_cons_cons.mp hc).1
    simp [hab]
  | cons x l ih =>
    have hx := hl x (by simp)
    obtain ⟨hax, htail⟩ := List.isChain_cons_cons.mp hc
    have hne := hp a ha x hx hax
    have heq := ih x hx (fun y hy => hl y (List.mem_cons_of_mem _ hy)) htail
    have ha' := hf a ha
    have hb' := hf b hb
    have hx' := hf x hx
    rw [List.length_cons]
    omega

private lemma noBicolorRoot {G : SimpleGraph ℕ} {S : Finset ℕ} {k : ℕ}
    (hcol : Col G S k) (hk : k ≤ 2) (v : ℕ) : ¬ Root G S v := by
  obtain ⟨f, hf, hp⟩ := hcol
  rintro ⟨u, w, l, he, _, hs, hc⟩
  have hv := hs v (by simp)
  have hpar := (chainParity f (fun x hx => (hf x hx).trans_le hk) hp
    (u :: (l ++ [w])) v v hv hv
    (fun x hx => hs x (List.mem_cons_of_mem _ hx)) hc).mp rfl
  simp only [List.length_cons, List.length_append, List.length_nil] at hpar
  obtain ⟨n, hn⟩ := he
  omega

private lemma approxBound (G : SimpleGraph ℕ) (S : Finset ℕ) (c k : ℕ)
    (hn : 3 ≤ S.card) (h : Run G S c) (hk : Opt G S k) :
    3 * c ≤ S.card * k := by
  by_cases hlarge : 3 ≤ k
  · rw [Nat.mul_comm 3 c]
    exact Nat.mul_le_mul (runBound G S c h) hlarge
  have hsmall : k ≤ 2 := by omega
  cases h with
  | nil => simp
  | @round S T j d _ _ hpeel hj _ hd =>
    have hTS : S = T := by
      cases hpeel with
      | stop => rfl
      | step _ hr _ => exact (noBicolorRoot hk.1 hsmall _ hr).elim
    subst T
    have hd' := runBound _ _ _ hd
    simp at hd'
    have hj' := hj.2 k hk.1
    exact Nat.mul_le_mul hn (by omega)

-- A singleton part at 0 and two parts distinguished by parity.
private def part (x : ℕ) : ℕ := if x = 0 then 2 else x % 2

private def tri : SimpleGraph ℕ where
  Adj x y := part x ≠ part y
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

private lemma triangle {S : Finset ℕ} {x y z : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (a : part x ≠ part y) (b : part y ≠ part z) (d : part z ≠ part x) :
    Root tri S x := by
  have xy : x ≠ y := fun h => a (congrArg part h)
  have yz : y ≠ z := fun h => b (congrArg part h)
  have xz : x ≠ z := fun h => d (congrArg part h.symm)
  exact ⟨y, z, [], by simp, by simp [xy, yz, xz], by simp [hx,hy,hz],
    by simp [tri, a, b, d]⟩

-- Keep two adjacent labels in different nonzero parts. Every other
-- nonzero vertex can be deleted using 0 and one of these labels.
private lemma leavePair (S : Finset ℕ) (a b : ℕ) (h0 : 0 ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (pa : 0 < a) (pb : 0 < b)
    (hab : part a ≠ part b) : Peel tri S {a,b} := by
  have h0a : part 0 ≠ part a := by simp [part, pa.ne']; omega
  have h0b : part 0 ≠ part b := by simp [part, pb.ne']; omega
  by_cases he : ∃ x ∈ S, x ≠ 0 ∧ x ≠ a ∧ x ≠ b
  · obtain ⟨x, hx, hx0, hxa, hxb⟩ := he
    have hroot : Root tri S x := by
      have hx2 : part x ≠ part 0 := by simp [part, hx0]; omega
      by_cases hax : part a = part x
      · exact triangle hx h0 hb hx2 h0b (by rw [← hax]; exact hab.symm)
      · exact triangle hx h0 ha hx2 h0a hax
    refine Peel.step hx hroot (leavePair (S.erase x) a b ?_ ?_ ?_ pa pb hab)
    · exact Finset.mem_erase.mpr ⟨Ne.symm hx0, h0⟩
    · exact Finset.mem_erase.mpr ⟨Ne.symm hxa, ha⟩
    · exact Finset.mem_erase.mpr ⟨Ne.symm hxb, hb⟩
  · refine Peel.step h0 (triangle h0 ha hb h0a hab h0b.symm) ?_
    have h : S.erase 0 = {a,b} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx0, hx⟩
        by_contra! hn
        exact he ⟨x, hx, hx0, hn.1, hn.2⟩
      · rintro (rfl | rfl)
        · exact ⟨pa.ne', ha⟩
        · exact ⟨pb.ne', hb⟩
    rw [h]
    exact Peel.stop _
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hx

private lemma optEdge {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : part a ≠ part b) (hc : Col tri S 2) : Opt tri S 2 := by
  refine ⟨hc, ?_⟩
  rintro j ⟨f, hf, hp⟩
  have := hp a ha b hb hab
  have := hf a ha
  have := hf b hb
  omega

private lemma optPair {a b : ℕ} (hab : part a ≠ part b) :
    Opt tri {a,b} 2 := by
  refine optEdge (by simp) (by simp) hab ⟨fun x => if x = a then 0 else 1, ?_, ?_⟩
  · intro x _
    dsimp
    split <;> decide
  · intro x hx y hy h
    have hn : x ≠ y := h.ne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    dsimp
    split_ifs <;> grind

private lemma allAtOnce {S : Finset ℕ} {k : ℕ} (hne : S.Nonempty)
    (hc : Opt tri S k) (hk : k ≤ 2) : Run tri S k := by
  exact Run.round hne (Finset.Subset.refl _) (Peel.stop _) hc hk
    (by rw [Finset.sdiff_self]; exact Run.nil)

private lemma one : Run tri {0} 1 := by
  refine allAtOnce (by simp) ⟨⟨fun _ => 0, by simp, ?_⟩, ?_⟩ (by decide)
  · simp [tri]
  · rintro j ⟨f, hf, _⟩
    have := hf 0 (by simp)
    omega

private lemma optThree (n : ℕ) (hn : 3 ≤ n) : Opt tri (Finset.range n) 3 := by
  refine ⟨⟨part, ?_, fun _ _ _ _ h => h⟩, ?_⟩
  · intro x _
    unfold part
    split <;> omega
  · rintro j ⟨f, hf, hp⟩
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have h2 : 2 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have := hf 0 h0
    have := hf 1 h1
    have := hf 2 h2
    have := hp 0 h0 1 h1 (by simp [tri, part])
    have := hp 0 h0 2 h2 (by simp [tri, part])
    have := hp 1 h1 2 h2 (by simp [tri, part])
    omega

-- Removing the singleton part first leaves a complete bipartite graph.
private lemma goodRun (n : ℕ) (hn : 3 ≤ n) : Run tri (Finset.range n) 3 := by
  let S := Finset.range n
  have h0 : 0 ∈ S := Finset.mem_range.mpr (by omega)
  have h1 : 1 ∈ S := Finset.mem_range.mpr (by omega)
  have h2 : 2 ∈ S := Finset.mem_range.mpr (by omega)
  have h1' := Finset.mem_erase.mpr (show 1 ≠ 0 ∧ 1 ∈ S from ⟨by decide, h1⟩)
  have h2' := Finset.mem_erase.mpr (show 2 ≠ 0 ∧ 2 ∈ S from ⟨by decide, h2⟩)
  have hr : Root tri S 0 := triangle h0 h1 h2 (by decide) (by decide) (by decide)
  have hc : Col tri (S.erase 0) 2 := by
    refine ⟨part, ?_, fun _ _ _ _ h => h⟩
    intro x hx
    simp only [part, if_neg (Finset.mem_erase.mp hx).1]
    omega
  have hd : S \ S.erase 0 = {0} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    grind
  exact Run.round ⟨1,h1'⟩ (Finset.erase_subset _ _)
    (Peel.step h0 hr (Peel.stop _)) (optEdge h1' h2' (by decide) hc)
    (by decide) (show Run tri (S \ S.erase 0) 1 by rw [hd]; exact one)

-- At the other extreme, spend two colors on the last two labels in
-- each round. Recursion on the removed vertices recovers the same family.
private lemma badRun (n : ℕ) (hn : 1 ≤ n) : Run tri (Finset.range n) n := by
  match n with
  | 0 => omega
  | 1 => simpa using one
  | 2 =>
    have h : Finset.range 2 = {0,1} := by decide
    rw [h]
    exact allAtOnce (by simp) (optPair (by decide)) (by decide)
  | a + 3 =>
    let S := Finset.range (a + 3)
    have h0 : 0 ∈ S := Finset.mem_range.mpr (by omega)
    have hx : a + 1 ∈ S := Finset.mem_range.mpr (by omega)
    have hy : a + 2 ∈ S := Finset.mem_range.mpr (by omega)
    have hxy : part (a + 1) ≠ part (a + 2) := by simp [part]; omega
    have hsub : {a+1,a+2} ⊆ S := by
      intro x h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> assumption
    have hd : S \ {a+1,a+2} = Finset.range (a+1) := by
      ext x
      simp [S]
      omega
    have hr : Run tri (S \ {a+1,a+2}) (a+1) := by
      rw [hd]
      exact badRun (a+1) (by omega)
    have h := Run.round (by simp) hsub
      (leavePair S _ _ h0 hx hy (by omega) (by omega) hxy) (optPair hxy) (by decide) hr
    rwa [show 2 + (a + 1) = a + 3 by omega] at h
termination_by n

theorem OMA.solution : type_of% @OMA.S_mo_227370.main := by
  refine ⟨?_, runCorrect, approxBound, ?_⟩
  · intro G S
    apply runExists
    intro T ht
    obtain ⟨v, l, he, hs, hc⟩ := oddWalk G T ht
    exact extractRoot G T v l he hs hc
  intro n hn
  exact ⟨tri, Finset.range n, Finset.card_range n, optThree n hn,
    badRun n (by omega), goodRun n hn⟩
