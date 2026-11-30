import OMAStatements.S_mo_355521

namespace OMA.P_mo_355521

open OMA.S_mo_355521

abbrev FS := Finset (Fin 4)

/-- Sources of the four embeddings, as sets of subsets of `Fin 4` ordered by inclusion. -/
def SA : Fin 4 → Finset FS
  | 0 => ∅
  | 1 => {{0}, {1}}
  | 2 => {{0}, {1}}
  | 3 => {{0}, {1}, {0, 1, 2}, {0, 1, 3}}

/-- Targets: add a point, a top, a bottom, or the middle point of the bowtie. -/
def SB : Fin 4 → Finset FS
  | 0 => {∅}
  | 1 => {{0}, {1}, {0, 1}}
  | 2 => {{0}, {1}, ∅}
  | 3 => {{0}, {1}, {0, 1, 2}, {0, 1, 3}, {0, 1}}

abbrev A (i : Fin 4) : Type := {s : FS // s ∈ SA i}
abbrev B (i : Fin 4) : Type := {s : FS // s ∈ SB i}

theorem sub (i : Fin 4) : SA i ⊆ SB i := by
  fin_cases i <;> decide

def e (i : Fin 4) : A i ↪o B i where
  toFun x := ⟨x.1, sub i x.2⟩
  inj' x y h := by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  map_rel_iff' := Iff.rfl

section forward

variable {L : Type} [PartialOrder L]

theorem lift0 (hl : IsLatticePoset L) : HasRightLifting L (e 0) := by
  obtain ⟨⟨c⟩, -⟩ := hl
  intro f
  refine ⟨⟨fun _ => c, monotone_const⟩, ?_⟩
  intro a
  exact absurd a.2 (by simp [SA])

theorem lift1 (hl : IsLatticePoset L) : HasRightLifting L (e 1) := by
  intro f
  obtain ⟨s, hs⟩ := (hl.2 (f ⟨{0}, by decide⟩) (f ⟨{1}, by decide⟩)).1
  let G : FS → L := fun t => if h : t ∈ SA 1 then f ⟨t, h⟩ else s
  have G0 : G {0} = f ⟨{0}, by decide⟩ := dif_pos (by decide)
  have G1 : G {1} = f ⟨{1}, by decide⟩ := dif_pos (by decide)
  have G2 : G {0, 1} = s := dif_neg (by decide)
  have u0 : f ⟨{0}, by decide⟩ ≤ s := hs.1 (by simp)
  have u1 : f ⟨{1}, by decide⟩ ≤ s := hs.1 (by simp)
  refine ⟨⟨fun x => G x.1, ?_⟩, ?_⟩
  · rintro ⟨xs, hx⟩ ⟨ys, hy⟩ hxy
    have h' : xs ≤ ys := hxy
    simp only [SB, Finset.mem_insert, Finset.mem_singleton] at hx hy
    show G xs ≤ G ys
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact le_rfl
      | exact absurd h' (by decide)
      | (rw [G0, G2]; exact u0)
      | (rw [G1, G2]; exact u1)
  · rintro ⟨t, ht⟩
    exact dif_pos ht

theorem lift2 (hl : IsLatticePoset L) : HasRightLifting L (e 2) := by
  intro f
  obtain ⟨s, hs⟩ := (hl.2 (f ⟨{0}, by decide⟩) (f ⟨{1}, by decide⟩)).2
  let G : FS → L := fun t => if h : t ∈ SA 2 then f ⟨t, h⟩ else s
  have G0 : G {0} = f ⟨{0}, by decide⟩ := dif_pos (by decide)
  have G1 : G {1} = f ⟨{1}, by decide⟩ := dif_pos (by decide)
  have G2 : G ∅ = s := dif_neg (by decide)
  have u0 : s ≤ f ⟨{0}, by decide⟩ := hs.1 (by simp)
  have u1 : s ≤ f ⟨{1}, by decide⟩ := hs.1 (by simp)
  refine ⟨⟨fun x => G x.1, ?_⟩, ?_⟩
  · rintro ⟨xs, hx⟩ ⟨ys, hy⟩ hxy
    have h' : xs ≤ ys := hxy
    simp only [SB, Finset.mem_insert, Finset.mem_singleton] at hx hy
    show G xs ≤ G ys
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact le_rfl
      | exact absurd h' (by decide)
      | (rw [G2, G0]; exact u0)
      | (rw [G2, G1]; exact u1)
  · rintro ⟨t, ht⟩
    exact dif_pos ht

theorem lift3 (hl : IsLatticePoset L) : HasRightLifting L (e 3) := by
  intro f
  have hx : (⟨{0}, by decide⟩ : A 3) ≤ ⟨{0, 1, 2}, by decide⟩ := by decide
  have hx' : (⟨{0}, by decide⟩ : A 3) ≤ ⟨{0, 1, 3}, by decide⟩ := by decide
  have hy : (⟨{1}, by decide⟩ : A 3) ≤ ⟨{0, 1, 2}, by decide⟩ := by decide
  have hy' : (⟨{1}, by decide⟩ : A 3) ≤ ⟨{0, 1, 3}, by decide⟩ := by decide
  obtain ⟨s, hs⟩ := (hl.2 (f ⟨{0}, by decide⟩) (f ⟨{1}, by decide⟩)).1
  have u0 : f ⟨{0}, by decide⟩ ≤ s := hs.1 (by simp)
  have u1 : f ⟨{1}, by decide⟩ ≤ s := hs.1 (by simp)
  have up : s ≤ f ⟨{0, 1, 2}, by decide⟩ := by
    apply hs.2
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact f.monotone hx
    · exact f.monotone hy
  have uq : s ≤ f ⟨{0, 1, 3}, by decide⟩ := by
    apply hs.2
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact f.monotone hx'
    · exact f.monotone hy'
  let G : FS → L := fun t => if h : t ∈ SA 3 then f ⟨t, h⟩ else s
  have G0 : G {0} = f ⟨{0}, by decide⟩ := dif_pos (by decide)
  have G1 : G {1} = f ⟨{1}, by decide⟩ := dif_pos (by decide)
  have Gp : G {0, 1, 2} = f ⟨{0, 1, 2}, by decide⟩ := dif_pos (by decide)
  have Gq : G {0, 1, 3} = f ⟨{0, 1, 3}, by decide⟩ := dif_pos (by decide)
  have Ga : G {0, 1} = s := dif_neg (by decide)
  refine ⟨⟨fun x => G x.1, ?_⟩, ?_⟩
  · rintro ⟨xs, hxs⟩ ⟨ys, hys⟩ hxy
    have h' : xs ≤ ys := hxy
    simp only [SB, Finset.mem_insert, Finset.mem_singleton] at hxs hys
    show G xs ≤ G ys
    rcases hxs with rfl | rfl | rfl | rfl | rfl <;>
      rcases hys with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact le_rfl
      | exact absurd h' (by decide)
      | (rw [G0, Gp]; exact f.monotone hx)
      | (rw [G0, Gq]; exact f.monotone hx')
      | (rw [G1, Gp]; exact f.monotone hy)
      | (rw [G1, Gq]; exact f.monotone hy')
      | (rw [G0, Ga]; exact u0)
      | (rw [G1, Ga]; exact u1)
      | (rw [Ga, Gp]; exact up)
      | (rw [Ga, Gq]; exact uq)
  · rintro ⟨t, ht⟩
    exact dif_pos ht

end forward

section backward

variable {L : Type} [PartialOrder L] [Finite L]

theorem least_of_directed (U : Set L) (hne : U.Nonempty)
    (hdir : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∃ w ∈ U, w ≤ u₁ ∧ w ≤ u₂) : ∃ m ∈ U, ∀ u ∈ U, m ≤ u := by
  obtain ⟨m, hm⟩ := (Set.toFinite U).exists_minimal hne
  refine ⟨m, hm.1, fun u hu => ?_⟩
  obtain ⟨w, hw, hwm, hwu⟩ := hdir m hm.1 u hu
  exact (hm.2 hw hwm).trans hwu

theorem greatest_of_directed (U : Set L) (hne : U.Nonempty)
    (hdir : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∃ w ∈ U, u₁ ≤ w ∧ u₂ ≤ w) : ∃ m ∈ U, ∀ u ∈ U, u ≤ m := by
  obtain ⟨m, hm⟩ := (Set.toFinite U).exists_maximal hne
  refine ⟨m, hm.1, fun u hu => ?_⟩
  obtain ⟨w, hw, hmw, huw⟩ := hdir m hm.1 u hu
  exact huw.trans (hm.2 hw hmw)

/-- A monotone map out of `A 1` (or `A 2`, the same two-point antichain) with given values. -/
def pairMap (i : Fin 4) (hi : SA i = {{0}, {1}}) (a b : L) : A i →o L where
  toFun x := if x.1 = {0} then a else b
  monotone' := by
    rintro ⟨xs, hx⟩ ⟨ys, hy⟩ hxy
    have h' : xs ≤ ys := hxy
    rw [hi] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact le_rfl
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
    · exact le_rfl

/-- The values of the bowtie map. -/
def bowVal (x y p q : L) (t : FS) : L :=
  if t = {0} then x else if t = {1} then y else if t = {0, 1, 2} then p else q

theorem bv0 (x y p q : L) : bowVal x y p q {0} = x := by
  rw [bowVal, if_pos rfl]

theorem bv1 (x y p q : L) : bowVal x y p q {1} = y := by
  rw [bowVal, if_neg (by decide), if_pos rfl]

theorem bv2 (x y p q : L) : bowVal x y p q {0, 1, 2} = p := by
  rw [bowVal, if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem bv3 (x y p q : L) : bowVal x y p q {0, 1, 3} = q := by
  rw [bowVal, if_neg (by decide), if_neg (by decide), if_neg (by decide)]

/-- A monotone map out of the bowtie `A 3`. -/
def bowMap (x y p q : L) (hxp : x ≤ p) (hxq : x ≤ q) (hyp : y ≤ p) (hyq : y ≤ q) :
    A 3 →o L where
  toFun t := bowVal x y p q t.1
  monotone' := by
    rintro ⟨xs, hx⟩ ⟨ys, hy⟩ hxy
    have h' : xs ≤ ys := hxy
    show bowVal x y p q xs ≤ bowVal x y p q ys
    simp only [SA, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
      | exact le_rfl
      | exact absurd h' (by decide)
      | (rw [bv0, bv2]; exact hxp)
      | (rw [bv0, bv3]; exact hxq)
      | (rw [bv1, bv2]; exact hyp)
      | (rw [bv1, bv3]; exact hyq)

theorem bow0 (x y p q : L) (h1 h2 h3 h4) (h) :
    bowMap x y p q h1 h2 h3 h4 ⟨{0}, h⟩ = x := by
  exact bv0 x y p q

theorem bow1 (x y p q : L) (h1 h2 h3 h4) (h) :
    bowMap x y p q h1 h2 h3 h4 ⟨{1}, h⟩ = y := by
  exact bv1 x y p q

theorem bow2 (x y p q : L) (h1 h2 h3 h4) (h) :
    bowMap x y p q h1 h2 h3 h4 ⟨{0, 1, 2}, h⟩ = p := by
  exact bv2 x y p q

theorem bow3 (x y p q : L) (h1 h2 h3 h4) (h) :
    bowMap x y p q h1 h2 h3 h4 ⟨{0, 1, 3}, h⟩ = q := by
  exact bv3 x y p q

theorem pair0 (i : Fin 4) (hi) (a b : L) (h) : pairMap i hi a b ⟨{0}, h⟩ = a := by
  show (if ({0} : FS) = {0} then a else b) = a
  rw [if_pos rfl]

theorem pair1 (i : Fin 4) (hi) (a b : L) (h) : pairMap i hi a b ⟨{1}, h⟩ = b := by
  show (if ({1} : FS) = {0} then a else b) = b
  rw [if_neg (by decide)]

theorem mem_ub {a b w : L} (ha : a ≤ w) (hb : b ≤ w) : w ∈ upperBounds ({a, b} : Set L) := by
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with h | h <;> rw [h] <;> assumption

theorem mem_lb {a b w : L} (ha : w ≤ a) (hb : w ≤ b) : w ∈ lowerBounds ({a, b} : Set L) := by
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with h | h <;> rw [h] <;> assumption

theorem upper_dir (h3 : HasRightLifting L (e 3)) (a b : L) :
    ∀ u₁ ∈ upperBounds ({a, b} : Set L), ∀ u₂ ∈ upperBounds ({a, b} : Set L),
      ∃ w ∈ upperBounds ({a, b} : Set L), w ≤ u₁ ∧ w ≤ u₂ := by
  intro u₁ hu₁ u₂ hu₂
  have ha1 : a ≤ u₁ := hu₁ (by simp)
  have hb1 : b ≤ u₁ := hu₁ (by simp)
  have ha2 : a ≤ u₂ := hu₂ (by simp)
  have hb2 : b ≤ u₂ := hu₂ (by simp)
  obtain ⟨g, hg⟩ := h3 (bowMap a b u₁ u₂ ha1 ha2 hb1 hb2)
  have v0 : g ⟨{0}, by decide⟩ = a := (hg ⟨{0}, by decide⟩).trans (bow0 _ _ _ _ _ _ _ _ _)
  have v1 : g ⟨{1}, by decide⟩ = b := (hg ⟨{1}, by decide⟩).trans (bow1 _ _ _ _ _ _ _ _ _)
  have vp : g ⟨{0, 1, 2}, by decide⟩ = u₁ :=
    (hg ⟨{0, 1, 2}, by decide⟩).trans (bow2 _ _ _ _ _ _ _ _ _)
  have vq : g ⟨{0, 1, 3}, by decide⟩ = u₂ :=
    (hg ⟨{0, 1, 3}, by decide⟩).trans (bow3 _ _ _ _ _ _ _ _ _)
  refine ⟨g ⟨{0, 1}, by decide⟩, mem_ub ?_ ?_, ?_, ?_⟩
  · calc a = g ⟨{0}, by decide⟩ := v0.symm
      _ ≤ _ := g.monotone (show (⟨{0}, by decide⟩ : B 3) ≤ ⟨{0, 1}, by decide⟩ by decide)
  · calc b = g ⟨{1}, by decide⟩ := v1.symm
      _ ≤ _ := g.monotone (show (⟨{1}, by decide⟩ : B 3) ≤ ⟨{0, 1}, by decide⟩ by decide)
  · calc g ⟨{0, 1}, by decide⟩ ≤ g ⟨{0, 1, 2}, by decide⟩ :=
          g.monotone (show (⟨{0, 1}, by decide⟩ : B 3) ≤ ⟨{0, 1, 2}, by decide⟩ by decide)
      _ = u₁ := vp
  · calc g ⟨{0, 1}, by decide⟩ ≤ g ⟨{0, 1, 3}, by decide⟩ :=
          g.monotone (show (⟨{0, 1}, by decide⟩ : B 3) ≤ ⟨{0, 1, 3}, by decide⟩ by decide)
      _ = u₂ := vq

theorem lower_dir (h3 : HasRightLifting L (e 3)) (a b : L) :
    ∀ u₁ ∈ lowerBounds ({a, b} : Set L), ∀ u₂ ∈ lowerBounds ({a, b} : Set L),
      ∃ w ∈ lowerBounds ({a, b} : Set L), u₁ ≤ w ∧ u₂ ≤ w := by
  intro u₁ hu₁ u₂ hu₂
  have ha1 : u₁ ≤ a := hu₁ (by simp)
  have hb1 : u₁ ≤ b := hu₁ (by simp)
  have ha2 : u₂ ≤ a := hu₂ (by simp)
  have hb2 : u₂ ≤ b := hu₂ (by simp)
  obtain ⟨g, hg⟩ := h3 (bowMap u₁ u₂ a b ha1 hb1 ha2 hb2)
  have v0 : g ⟨{0}, by decide⟩ = u₁ := (hg ⟨{0}, by decide⟩).trans (bow0 _ _ _ _ _ _ _ _ _)
  have v1 : g ⟨{1}, by decide⟩ = u₂ := (hg ⟨{1}, by decide⟩).trans (bow1 _ _ _ _ _ _ _ _ _)
  have vp : g ⟨{0, 1, 2}, by decide⟩ = a :=
    (hg ⟨{0, 1, 2}, by decide⟩).trans (bow2 _ _ _ _ _ _ _ _ _)
  have vq : g ⟨{0, 1, 3}, by decide⟩ = b :=
    (hg ⟨{0, 1, 3}, by decide⟩).trans (bow3 _ _ _ _ _ _ _ _ _)
  refine ⟨g ⟨{0, 1}, by decide⟩, mem_lb ?_ ?_, ?_, ?_⟩
  · calc g ⟨{0, 1}, by decide⟩ ≤ g ⟨{0, 1, 2}, by decide⟩ :=
          g.monotone (show (⟨{0, 1}, by decide⟩ : B 3) ≤ ⟨{0, 1, 2}, by decide⟩ by decide)
      _ = a := vp
  · calc g ⟨{0, 1}, by decide⟩ ≤ g ⟨{0, 1, 3}, by decide⟩ :=
          g.monotone (show (⟨{0, 1}, by decide⟩ : B 3) ≤ ⟨{0, 1, 3}, by decide⟩ by decide)
      _ = b := vq
  · calc u₁ = g ⟨{0}, by decide⟩ := v0.symm
      _ ≤ _ := g.monotone (show (⟨{0}, by decide⟩ : B 3) ≤ ⟨{0, 1}, by decide⟩ by decide)
  · calc u₂ = g ⟨{1}, by decide⟩ := v1.symm
      _ ≤ _ := g.monotone (show (⟨{1}, by decide⟩ : B 3) ≤ ⟨{0, 1}, by decide⟩ by decide)

theorem lattice_of_lifting (h : ∀ i, HasRightLifting L (e i)) : IsLatticePoset L := by
  refine ⟨?_, fun a b => ⟨?_, ?_⟩⟩
  · obtain ⟨g, -⟩ := h 0 ⟨fun x => absurd x.2 (by simp [SA]), fun x => absurd x.2 (by simp [SA])⟩
    exact ⟨g ⟨∅, by decide⟩⟩
  · have hne : (upperBounds ({a, b} : Set L)).Nonempty := by
      obtain ⟨g, hg⟩ := h 1 (pairMap 1 rfl a b)
      have v0 : g ⟨{0}, by decide⟩ = a := (hg ⟨{0}, by decide⟩).trans (pair0 _ _ _ _ _)
      have v1 : g ⟨{1}, by decide⟩ = b := (hg ⟨{1}, by decide⟩).trans (pair1 _ _ _ _ _)
      refine ⟨g ⟨{0, 1}, by decide⟩, mem_ub ?_ ?_⟩
      · calc a = g ⟨{0}, by decide⟩ := v0.symm
          _ ≤ _ := g.monotone (show (⟨{0}, by decide⟩ : B 1) ≤ ⟨{0, 1}, by decide⟩ by decide)
      · calc b = g ⟨{1}, by decide⟩ := v1.symm
          _ ≤ _ := g.monotone (show (⟨{1}, by decide⟩ : B 1) ≤ ⟨{0, 1}, by decide⟩ by decide)
    obtain ⟨m, hm, hmin⟩ := least_of_directed _ hne (upper_dir (h 3) a b)
    exact ⟨m, hm, hmin⟩
  · have hne : (lowerBounds ({a, b} : Set L)).Nonempty := by
      obtain ⟨g, hg⟩ := h 2 (pairMap 2 rfl a b)
      have v0 : g ⟨{0}, by decide⟩ = a := (hg ⟨{0}, by decide⟩).trans (pair0 _ _ _ _ _)
      have v1 : g ⟨{1}, by decide⟩ = b := (hg ⟨{1}, by decide⟩).trans (pair1 _ _ _ _ _)
      refine ⟨g ⟨∅, by decide⟩, mem_lb ?_ ?_⟩
      · calc g ⟨∅, by decide⟩ ≤ g ⟨{0}, by decide⟩ :=
              g.monotone (show (⟨∅, by decide⟩ : B 2) ≤ ⟨{0}, by decide⟩ by decide)
          _ = a := v0
      · calc g ⟨∅, by decide⟩ ≤ g ⟨{1}, by decide⟩ :=
              g.monotone (show (⟨∅, by decide⟩ : B 2) ≤ ⟨{1}, by decide⟩ by decide)
          _ = b := v1
    obtain ⟨m, hm, hmax⟩ := greatest_of_directed _ hne (lower_dir (h 3) a b)
    exact ⟨m, hm, hmax⟩

end backward

end OMA.P_mo_355521

open OMA.S_mo_355521 in
theorem OMA.solution : type_of% @OMA.S_mo_355521.main := by
  refine ⟨4, OMA.P_mo_355521.A, OMA.P_mo_355521.B, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    OMA.P_mo_355521.e, ?_⟩
  intro L _ _
  constructor
  · intro hl i
    fin_cases i
    · exact OMA.P_mo_355521.lift0 hl
    · exact OMA.P_mo_355521.lift1 hl
    · exact OMA.P_mo_355521.lift2 hl
    · exact OMA.P_mo_355521.lift3 hl
  · exact OMA.P_mo_355521.lattice_of_lifting
