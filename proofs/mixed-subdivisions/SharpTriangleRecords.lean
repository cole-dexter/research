import Mathlib.Tactic

namespace PlanarTriangulation.MixedSubdivision.SharpTriangleRecords

/-!
# Records in two projected paths

Theorem A starts with two strictly increasing paths satisfying the separation
condition obtained from disjoint Cayley faces. We prove that such lists have
a common ordering in which every path entry strictly improves its own
projection over every earlier entry. The derivation of separation from the
geometry, the lift realizing records and the block triangulation are written
proofs in the manuscript.
-/

variable {α : Type*}

/-- Both paths are retained as sublists, and every site improves the
coordinates of all paths it belongs to over every earlier site. -/
def Retains (x y : α → ℝ) (p q w : List α) : Prop :=
  p.Sublist w ∧ q.Sublist w ∧ (∀ v ∈ w, v ∈ p ∨ v ∈ q) ∧
  w.Pairwise (fun a b => (b ∈ p → x a < x b) ∧ (b ∈ q → y a < y b))

private lemma prepend {x y : α → ℝ} {p q u v w : List α} {a : α}
    (h : Retains x y u v w)
    (hp : p.Sublist (a :: w)) (hq : q.Sublist (a :: w))
    (ha : a ∈ p ∨ a ∈ q)
    (hu : u.Sublist p) (hv : v.Sublist q)
    (hpu : ∀ b ∈ p, b = a ∨ b ∈ u) (hqv : ∀ b ∈ q, b = a ∨ b ∈ v)
    (hx : ∀ b ∈ u, x a < x b) (hy : ∀ b ∈ v, y a < y b) :
    Retains x y p q (a :: w) := by
  obtain ⟨_, _, cover, pairs⟩ := h
  have ne : ∀ b ∈ w, b ≠ a := by
    intro b hb e
    subst b
    rcases cover a hb with hu' | hv'
    · exact (lt_irrefl _) (hx a hu')
    · exact (lt_irrefl _) (hy a hv')
  refine ⟨hp, hq, ?_, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ha
    · exact (cover b hb').imp (fun e => hu.subset e) (fun e => hv.subset e)
  · intro b hb
    exact ⟨fun e => hx b ((hpu b e).resolve_left (ne b hb)),
           fun e => hy b ((hqv b e).resolve_left (ne b hb))⟩
  · refine pairs.imp_of_mem ?_
    intro c b _ hb h
    exact ⟨fun e => h.1 ((hpu b e).resolve_left (ne b hb)),
           fun e => h.2 ((hqv b e).resolve_left (ne b hb))⟩

/-- The merge in Section 2.5, including tied projections and shared sites. -/
theorem mergeRecords (x y : α → ℝ) (p q : List α)
    (hp : p.Pairwise (fun a b => x a < x b))
    (hq : q.Pairwise (fun a b => y a < y b))
    (sep : ∀ a ∈ p, ∀ b ∈ q, a ≠ b → x b < x a ∨ y a < y b) :
    ∃ w, Retains x y p q w := by
  induction p generalizing q with
  | nil =>
    exact ⟨q, List.nil_sublist _, List.Sublist.refl _, fun _ h => Or.inr h,
      hq.imp (fun h => ⟨by simp, fun _ => h⟩)⟩
  | cons a p ih =>
    induction q with
    | nil =>
      exact ⟨a :: p, List.Sublist.refl _, List.nil_sublist _, fun _ h => Or.inl h,
        hp.imp (fun h => ⟨fun _ => h, by simp⟩)⟩
    | cons b q jh =>
      obtain ⟨hx,hp'⟩ := List.pairwise_cons.mp hp
      obtain ⟨hy,hq'⟩ := List.pairwise_cons.mp hq
      by_cases e : a = b
      · subst b
        obtain ⟨w,h⟩ := ih q hp' hq' (fun u hu v hv =>
          sep u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
        exact ⟨a :: w, prepend h (h.1.cons_cons _) (h.2.1.cons_cons _) (by simp)
          ((List.Sublist.refl p).cons _) ((List.Sublist.refl q).cons _)
          (fun _ => List.mem_cons.mp) (fun _ => List.mem_cons.mp) hx hy⟩
      rcases sep a (by simp) b (by simp) e with left | right
      · obtain ⟨w,h⟩ := jh hq' (fun u hu v hv => sep u hu v (List.mem_cons_of_mem _ hv))
        refine ⟨b :: w, prepend h (h.1.cons _) (h.2.1.cons_cons _) (by simp)
          (List.Sublist.refl _) ((List.Sublist.refl q).cons _)
          (fun _ h' => Or.inr h') (fun _ => List.mem_cons.mp) ?_ hy⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact left
        · exact left.trans (hx c hc')
      · obtain ⟨w,h⟩ := ih (b :: q) hp' hq
          (fun u hu => sep u (List.mem_cons_of_mem _ hu))
        refine ⟨a :: w, prepend h (h.1.cons_cons _) (h.2.1.cons _) (by simp)
          ((List.Sublist.refl p).cons _) (List.Sublist.refl _)
          (fun _ => List.mem_cons.mp) (fun _ h' => Or.inr h') hx ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact right
        · exact right.trans (hy c hc')

/-- Consequence of merging the two longest paths, with a record on the
third ray whenever its original path was nonempty. -/
theorem finiteGap {u v w K R : ℕ} (hu : w ≤ u) (hv : w ≤ v)
    (total : K = u + v + w) (retain : u + v + (if w = 0 then 0 else 1) ≤ R) :
    min K ((2 * K + 2) / 3 + 1) ≤ R := by
  split at retain <;> omega

/-- For the three integer blocks the number of levels available from a
noncentral anchor is smaller than the regular score at the center. -/
theorem noncentralCap {r a b c : ℕ} (hr : r ≤ a) :
    (a - r + 1) + (r + b + 1) < 3 + a + b + c - min a (min b c) := by
  omega

/-- Arithmetic of the balanced construction for every requested K ≥ 6. -/
theorem balancedSharpness (K : ℕ) (hK : 6 ≤ K) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ a + 1 ∧
      K = 3 + a + b + c ∧ K - min a (min b c) = min K ((2 * K + 2) / 3 + 1) := by
  refine ⟨(K - 3) / 3, (K - 2) / 3, (K - 1) / 3, ?_⟩
  omega

#print axioms mergeRecords
#print axioms finiteGap
#print axioms noncentralCap
#print axioms balancedSharpness

end PlanarTriangulation.MixedSubdivision.SharpTriangleRecords
