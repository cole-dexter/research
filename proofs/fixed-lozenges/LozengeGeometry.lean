import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace LozengeGeometry

abbrev Point := ℤ × ℤ

private def minCoord (f : Point → ℤ) (s : Finset Point) (h : s.Nonempty) :=
  (s.image f).min' (h.image f)

private def maxCoord (f : Point → ℤ) (s : Finset Point) (h : s.Nonempty) :=
  (s.image f).max' (h.image f)

private def diag (p : Point) := p.1+p.2

/-- Side length lost by translating this cluster of downward-pointing triangles. -/
def span (s : Finset Point) (h : s.Nonempty) : ℤ :=
  maxCoord diag s h - minCoord Prod.fst s h - minCoord Prod.snd s h

private theorem min_le (f : Point → ℤ) (s : Finset Point) (h : s.Nonempty) {p} (hp : p∈s) :
    minCoord f s h ≤ f p := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)

private theorem le_max (f : Point → ℤ) (s : Finset Point) (h : s.Nonempty) {p} (hp : p∈s) :
    f p ≤ maxCoord f s h := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)

private theorem min_attained (f : Point → ℤ) (s : Finset Point) (h : s.Nonempty) :
    ∃ p∈s, f p = minCoord f s h :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

private theorem max_attained (f : Point → ℤ) (s : Finset Point) (h : s.Nonempty) :
    ∃ p∈s, f p = maxCoord f s h :=
  Finset.mem_image.mp (Finset.max'_mem _ _)

theorem span_eq_of_extrema (s : Finset Point) (h : s.Nonempty) {a b c : Point}
    (ha : a∈s) (hb : b∈s) (hc : c∈s)
    (extrema : ∀ p∈s, a.1≤p.1 ∧ b.2≤p.2 ∧ p.1+p.2≤c.1+c.2) :
    span s h = (c.1+c.2)-a.1-b.2 := by
  obtain ⟨i,hi,ei⟩ := min_attained Prod.fst s h
  obtain ⟨j,hj,ej⟩ := min_attained Prod.snd s h
  obtain ⟨k,hk,ek⟩ := max_attained diag s h
  have h₁ := (extrema i hi).1
  have h₂ := (extrema j hj).2.1
  have h₃ := (extrema k hk).2.2
  have x := min_le Prod.fst s h ha
  have y := min_le Prod.snd s h hb
  have z := le_max diag s h hc
  unfold span
  dsimp [diag] at ei ej ek z
  omega

theorem span_nonneg (s : Finset Point) (h : s.Nonempty) : 0≤span s h := by
  obtain ⟨p,hp⟩ := h
  have hx := min_le Prod.fst s ⟨p,hp⟩ hp
  have hy := min_le Prod.snd s ⟨p,hp⟩ hp
  have hd := le_max diag s ⟨p,hp⟩ hp
  unfold span
  dsimp [diag] at hd
  omega

/-- A translation places every downward triangle in the board of side n. -/
def Fits (s : Finset Point) (n : ℕ) (t : Point) : Prop :=
  ∀ p∈s, 0≤t.1+p.1 ∧ 0≤t.2+p.2 ∧ t.1+t.2+p.1+p.2+2≤n

private theorem fits_iff (s : Finset Point) (h : s.Nonempty) (n : ℕ) (t : Point) :
    Fits s n t ↔ 0≤t.1+minCoord Prod.fst s h ∧ 0≤t.2+minCoord Prod.snd s h ∧
      t.1+t.2+maxCoord diag s h+2≤n := by
  constructor
  · intro fit
    obtain ⟨x,hx,ex⟩ := min_attained Prod.fst s h
    obtain ⟨y,hy,ey⟩ := min_attained Prod.snd s h
    obtain ⟨d,hd,ed⟩ := max_attained diag s h
    have h1 := (fit x hx).1
    have h2 := (fit y hy).2.1
    have h3 := (fit d hd).2.2
    dsimp [diag] at ex ey ed
    omega
  · rintro ⟨h1,h2,h3⟩ p hp
    have hx := min_le Prod.fst s h hp
    have hy := min_le Prod.snd s h hp
    have hd := le_max diag s h hp
    dsimp [diag] at hd
    omega

private abbrev Ranks (d : ℕ) := Σ j : Fin d, Fin j.val

/-- Translate the two coordinate minima to zero and encode (x,y) by
the pair i=x, j=x+y+1 with 0≤i<j<n−span. -/
private def placementEquiv (s : Finset Point) (h : s.Nonempty) (n : ℕ) :
    {t : Point // Fits s n t} ≃ Ranks ((n:ℤ)-span s h).toNat where
  toFun t := by
    let x := t.val.1+minCoord Prod.fst s h
    let y := t.val.2+minCoord Prod.snd s h
    have hj : x.toNat+y.toNat+1 < ((n:ℤ)-span s h).toNat := by
      obtain ⟨hx,hy,hd⟩ := (fits_iff s h n _).mp t.property
      dsimp [x,y,span]
      omega
    exact ⟨⟨x.toNat+y.toNat+1,hj⟩,⟨x.toNat,by
      change x.toNat<x.toNat+y.toNat+1
      omega⟩⟩
  invFun p := by
    let t : Point := ((p.2.val:ℤ)-minCoord Prod.fst s h,
      (p.1.val:ℤ)-(p.2.val:ℤ)-1-minCoord Prod.snd s h)
    refine ⟨t,(fits_iff s h n t).mpr ?_⟩
    have hi := p.2.isLt
    have hj := p.1.isLt
    dsimp [t,span] at hj ⊢
    omega
  left_inv t := by
    obtain ⟨hx,hy,hd⟩ := (fits_iff s h n _).mp t.property
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega
  right_inv p := by
    have hi := p.2.isLt
    apply Sigma.ext
    · apply Fin.ext
      dsimp
      omega
    · apply (Fin.heq_ext_iff (by dsimp; omega)).mpr
      dsimp
      omega

private theorem card_ranks (d : ℕ) : Fintype.card (Ranks d) = d.choose 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => x)]
  induction d with
  | zero => decide
  | succ d ih => rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ]; simp [Nat.add_comm]

/-- The exact translation count, including boards with fewer than two
remaining coordinate positions. -/
theorem translation_count (s : Finset Point) (h : s.Nonempty) (n : ℕ) :
    Nat.card {t : Point // Fits s n t} = (n-(span s h).toNat).choose 2 := by
  rw [Nat.card_congr (placementEquiv s h n),Nat.card_eq_fintype_card,card_ranks]
  congr 1
  have := span_nonneg s h
  omega

/-- Equal or adjacent points of the triangular lattice. -/
def Axial (p q : Point) : Prop :=
  -1≤q.1-p.1 ∧ q.1-p.1≤1 ∧ -1≤q.2-p.2 ∧ q.2-p.2≤1 ∧
  -1≤(q.1+q.2)-(p.1+p.2) ∧ (q.1+q.2)-(p.1+p.2)≤1

def Orientation (o : Point) : Prop := o=(0,0) ∨ o=(1,0) ∨ o=(0,1)

/-- Shared lower or upper triangles force the lower positions to be equal
or to differ by one axial step. -/
theorem axial_of_collision {p q u v : Point} (hu : Orientation u) (hv : Orientation v)
    (collision : p=q ∨ p+u=q+v) : Axial p q := by
  rcases collision with rfl | eq
  · simp [Axial]
  · have ex := congrArg Prod.fst eq
    have ey := congrArg Prod.snd eq
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      dsimp [Axial] at ex ey ⊢ <;> omega

private theorem min_insert (f : Point → ℤ) (s : Finset Point) (h : s.Nonempty) (q : Point) :
    minCoord f (insert q s) (s.insert_nonempty q) = min (f q) (minCoord f s h) := by
  simp only [minCoord,Finset.image_insert,Finset.min'_insert _ _ (h.image f)]

private theorem max_insert (f : Point → ℤ) (s : Finset Point) (h : s.Nonempty) (q : Point) :
    maxCoord f (insert q s) (s.insert_nonempty q) = max (f q) (maxCoord f s h) := by
  simp only [maxCoord,Finset.image_insert,Finset.max'_insert _ _ (h.image f)]

theorem span_insert_le (s : Finset Point) (h : s.Nonempty) {p q : Point}
    (hp : p∈s) (step : Axial p q) :
    span (insert q s) (s.insert_nonempty q) ≤ span s h+1 := by
  simp only [span,max_insert _ s h,min_insert _ s h]
  have hx := min_le Prod.fst s h hp
  have hy := min_le Prod.snd s h hp
  have hd := le_max diag s h hp
  dsimp [diag,Axial] at hd step ⊢
  omega

/-- The cut characterization of a connected graph on a given finite label set. -/
def CutConnected {ι : Type*} (labels : Finset ι) (edge : ι → ι → Prop) : Prop :=
  ∀ a : Finset ι, a.Nonempty → a ⊂ labels →
    ∃ i∈a, ∃ j∈labels, j∉a ∧ edge i j

/-- Different labels may have the same downward-triangle position. Growing a
connected set by one adjacent label increases its span by at most one. -/
theorem component_span_le {ι : Type*} [DecidableEq ι] (labels : Finset ι)
    (hn : labels.Nonempty) (edge : ι → ι → Prop) (connected : CutConnected labels edge)
    (pos : ι → Point) (step : ∀ i∈labels, ∀ j∈labels, edge i j → Axial (pos i) (pos j)) :
    span (labels.image pos) (hn.image pos) ≤ (labels.card:ℤ)-1 := by
  have grow (n : ℕ) (a : Finset ι) (ha : a.Nonempty) (sub : a⊆labels)
      (count : labels.card-a.card ≤ n)
      (bound : span (a.image pos) (ha.image pos) ≤ (a.card:ℤ)-1) :
      span (labels.image pos) (hn.image pos) ≤ (labels.card:ℤ)-1 := by
    induction n generalizing a with
    | zero =>
      have eq := Finset.eq_of_subset_of_card_le sub (by omega)
      subst a
      exact bound
    | succ n ih =>
      by_cases eq : a=labels
      · subst a; exact bound
      · have hss : a ⊂ labels := Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩
        obtain ⟨i,hi,j,hj,hja,he⟩ := connected a ha hss
        have add : (insert j a).card = a.card+1 := Finset.card_insert_of_notMem hja
        apply ih (insert j a) (a.insert_nonempty j) (Finset.insert_subset hj sub) (by omega)
        have up := span_insert_le (a.image pos) (ha.image pos) (Finset.mem_image_of_mem pos hi)
          (step i (sub hi) j hj he)
        simp only [Finset.image_insert]
        rw [add]
        omega
  obtain ⟨i,hi⟩ := hn
  apply grow labels.card {i} (Finset.singleton_nonempty _) (by simpa using hi) (by omega)
  simp [span,maxCoord,minCoord,diag]

/-- Path connectivity implies the cut condition used to grow the cluster. -/
theorem cutConnected_of_paths {ι : Type*} (labels : Finset ι) (edge : ι → ι → Prop)
    (paths : ∀ a b : {i // i∈labels},
      Relation.ReflTransGen (fun i j => edge i.val j.val) a b) : CutConnected labels edge := by
  intro t ht sub
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb,out⟩ := Finset.exists_of_ssubset sub
  by_contra no_edge
  have closed (i j : {i // i∈labels}) (hin : i.val∈t) (he : edge i.val j.val) : j.val∈t := by
    by_contra hn
    exact no_edge ⟨i.val,hin,j.val,j.property,hn,he⟩
  let first : {i // i∈labels} := ⟨a,sub.le ha⟩
  have stays {last : {i // i∈labels}}
      (walk : Relation.ReflTransGen (fun i j => edge i.val j.val) first last) : last.val∈t := by
    induction walk with
    | refl => exact ha
    | tail _ he ih => exact closed _ _ ih he
  exact out (stays (paths first ⟨b,hb⟩))

/-- A connected collision component on t labeled lozenges contributes exactly
choose(n-b,2) translations, with a fixed b<t independent of board size. -/
theorem collision_component_count {ι : Type*} [DecidableEq ι] (labels : Finset ι)
    (hn : labels.Nonempty) (pos orient : ι → Point)
    (horient : ∀ i∈labels, Orientation (orient i)) (edge : ι → ι → Prop)
    (collision : ∀ i∈labels, ∀ j∈labels, edge i j →
      pos i = pos j ∨ pos i + orient i = pos j + orient j)
    (paths : ∀ a b : {i // i∈labels}, Relation.ReflTransGen (fun i j => edge i.val j.val) a b) :
    let offsets := labels.image pos
    let b := (span offsets (hn.image pos)).toNat
    b < labels.card ∧ ∀ n, Nat.card {t : Point // Fits offsets n t} = (n-b).choose 2 := by
  dsimp only
  refine ⟨?_,translation_count _ _⟩
  have hu := component_span_le labels hn edge (cutConnected_of_paths labels edge paths) pos
    (fun i hi j hj he => axial_of_collision (horient i hi) (horient j hj) (collision i hi j hj he))
  have := span_nonneg (labels.image pos) (hn.image pos)
  omega

end LozengeGeometry
