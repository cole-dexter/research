import FlipDefect
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! The cyclically symmetrized local slack of the closed-neighborhood edge count.
Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

namespace FlipGraph
namespace Endpoint

noncomputable def flag (p : Prop) : ℤ := by classical exact if p then 1 else 0

variable {V : Type*} [Fintype V]

private theorem flagsum (rel : V → V → Prop) (v : V) :
    ∑ x, flag (rel v x) = ((neighbors rel v).card : ℤ) := by
  classical
  simp only [neighbors, Finset.card_filter, Nat.cast_sum, flag, apply_ite, Nat.cast_one, Nat.cast_zero]

private theorem flagAbsorb {p q : Prop} (h : p → q) : flag q * flag p = flag p := by
  classical
  by_cases hp : p <;> simp [flag, *]

private theorem sum_closed (g : Coloring V) (v : V) (f : V → ℤ) :
    ∑ x ∈ g.closed v, f x = f v + ∑ x, flag (g.adj v x) * f x := by
  classical
  have hn : v ∉ neighbors g.adj v := by simp [Coloring.adj, g.blue_irrefl, g.red_irrefl]
  rw [Coloring.closed, Finset.sum_insert hn, neighbors, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : g.adj v x <;> simp [flag, hx]

omit [Fintype V] in
private theorem ordered_cast (rel : V → V → Prop) (s : Finset V) :
    (orderedEdges rel s : ℤ) = ∑ x ∈ s, ∑ y ∈ s, flag (rel x y) := by
  classical
  simp only [orderedEdges, Finset.card_filter, Nat.cast_sum, flag, apply_ite, Nat.cast_one, Nat.cast_zero]

theorem closed_count (g : Coloring V) (v : V) (rel : V → V → Prop)
    (hs : ∀ {x y}, rel x y → rel y x) (hi : ∀ x, ¬rel x x)
    (ha : ∀ {x y}, rel x y → g.adj x y) :
    (orderedEdges rel (g.closed v) : ℤ) = 2 * (neighbors rel v).card +
      ∑ x, ∑ y, flag (g.adj v x) * flag (g.adj v y) * flag (rel x y) := by
  classical
  rw [ordered_cast, sum_closed]
  simp_rw [sum_closed]
  have first (x : V) : flag (g.adj v x) * flag (rel v x) = flag (rel v x) :=
    flagAbsorb ha
  have back (x : V) : flag (rel x v) = flag (rel v x) :=
    congrArg flag (propext ⟨hs, hs⟩)
  simp_rw [mul_add, Finset.mul_sum, ← mul_assoc, back, first, Finset.sum_add_distrib,
    flagsum]
  simp [flag, hi]
  ring

/-- The discrepancy at the center of an ordered wedge. Wedges always have distinct ends. -/
noncomputable def slack (g : Coloring V) (v x y : V) : ℤ := by
  classical
  exact (if x = y then 0 else flag (g.blue v x) * flag (g.blue v y)) -
    flag (g.adj v x) * flag (g.adj v y) * (flag (g.blue x y) - flag (g.red x y))

/-- Total discrepancy of the three possible centers on one ordered vertex triple. -/
noncomputable def cyclicSlack (g : Coloring V) (v x y : V) : ℤ :=
  slack g v x y + slack g x y v + slack g y v x

private theorem wedge_count [DecidableEq V] (g : Coloring V) (v : V) (b : ℕ)
    (hd : (neighbors g.blue v).card = b) :
    (∑ x, ∑ y, (if x = y then (0 : ℤ) else flag (g.blue v x) * flag (g.blue v y))) =
      (b : ℤ) * b - b := by
  classical
  have term (x y : V) :
      (if x = y then (0 : ℤ) else flag (g.blue v x) * flag (g.blue v y)) =
        flag (g.blue v x) * flag (g.blue v y) -
        (if x = y then flag (g.blue v y) else 0) := by
    by_cases he : x = y
    · subst y
      by_cases hx : g.blue v x <;> simp [flag, hx]
    · simp [he]
  simp_rw [term, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Finset.sum_ite_eq, ← Finset.sum_mul, flagsum, hd]

theorem center_balance (g : Coloring V) (v : V) {b r : ℕ}
    (hbdeg : (neighbors g.blue v).card = b) (hrdeg : (neighbors g.red v).card = r) :
    ((orderedEdges g.blue (g.closed v) : ℤ) - orderedEdges g.red (g.closed v) - 2)
        + (∑ x, ∑ y, slack g v x y) = (b : ℤ) * (b+1) - 2*(r+1) := by
  classical
  have hb := closed_count g v g.blue g.blue_symm g.blue_irrefl (fun h => Or.inl h)
  have hr := closed_count g v g.red g.red_symm g.red_irrefl (fun h => Or.inr h)
  rw [hbdeg] at hb
  rw [hrdeg] at hr
  simp only [slack, mul_sub, Finset.sum_sub_distrib]
  rw [wedge_count g v b hbdeg, mul_add, mul_one]
  omega

private theorem center_bound {g : Coloring V} {b r : ℕ} (h : IsFlip g b r) (v : V) :
    ∑ x, ∑ y, slack g v x y ≤ (b : ℤ) * (b+1) - 2*(r+1) := by
  have hc := center_balance g v (h.blue_degree v) (h.red_degree v)
  have hm := h.more_blue v
  omega

omit [Fintype V] in
private theorem alternatives (g : Coloring V) (v x : V) :
    (g.blue v x ∧ ¬g.red v x) ∨ (¬g.blue v x ∧ g.red v x) ∨
    (¬g.blue v x ∧ ¬g.red v x) := by
  by_cases hb : g.blue v x
  · exact Or.inl ⟨hb, g.disjoint hb⟩
  by_cases hr : g.red v x
  · exact Or.inr (Or.inl ⟨hb, hr⟩)
  · exact Or.inr (Or.inr ⟨hb, hr⟩)

private noncomputable def sign (g : Coloring V) (v x : V) : ℤ :=
  flag (g.blue v x) - flag (g.red v x)

omit [Fintype V] in
/-- On a triangle the signed remainder is the sum of the two incident signs
minus twice the sign opposite the center. Off a triangle there is no remainder. -/
private theorem local_balance (g : Coloring V) (v x y : V) :
    2 * (slack g v x y - badWedge g v x y) =
      (open Classical in if g.adj v x ∧ g.adj v y ∧ g.adj x y then
        sign g v x + sign g v y - 2 * sign g x y else 0) := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [slack, badWedge, flag, Coloring.adj, g.blue_irrefl, g.red_irrefl]
  rcases alternatives g v x with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rcases alternatives g v y with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;>
    rcases alternatives g x y with ⟨h₅,h₆⟩ | ⟨h₅,h₆⟩ | ⟨h₅,h₆⟩ <;>
    simp [slack, badWedge, sign, flag, Coloring.adj, hxy, h₁,h₂,h₃,h₄,h₅,h₆]

omit [Fintype V] in
private theorem adj_swap (g : Coloring V) (v x : V) : g.adj x v ↔ g.adj v x := by
  constructor <;> rintro (h|h) <;> first | exact Or.inl (g.blue_symm h) | exact Or.inr (g.red_symm h)

omit [Fintype V] in
private theorem sign_swap (g : Coloring V) (v x : V) : sign g x v = sign g v x := by
  have hb : g.blue x v ↔ g.blue v x := ⟨g.blue_symm, g.blue_symm⟩
  have hr : g.red x v ↔ g.red v x := ⟨g.red_symm, g.red_symm⟩
  simp only [sign, hb, hr]

omit [Fintype V] in
/-- Rotating the center cancels the signed remainder, including on repeated vertices. -/
theorem cyclic_balance (g : Coloring V) (v x y : V) :
    cyclicSlack g v x y = (badWedge g v x y : ℤ) + badWedge g x y v + badWedge g y v x := by
  classical
  have h := local_balance g v x y
  have h' := local_balance g x y v
  have h'' := local_balance g y v x
  simp only [adj_swap g v x, adj_swap g v y, adj_swap g x y, sign_swap g v x,
    sign_swap g v y, sign_swap g x y] at h' h''
  dsimp only [cyclicSlack]
  by_cases a : g.adj v x <;> by_cases b : g.adj v y <;> by_cases c : g.adj x y <;>
    simp only [a,b,c,and_self,and_false,and_true,if_true,if_false] at h h' h'' <;>
    omega


private noncomputable def total (f : V → V → V → ℤ) : ℤ := ∑ a, ∑ b, ∑ c, f a b c

private theorem total_rotate (f : V → V → V → ℤ) :
    total (fun a b c => f b c a) = total f := by
  unfold total
  calc
    _ = ∑ b, ∑ a, ∑ c, f b c a := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem total_three (f : V → V → V → ℤ) :
    total (fun a b c => f a b c + f b c a + f c a b) = 3 * total f := by
  have h := total_rotate f
  have h' := total_rotate (fun a b c => f b c a)
  simp only [total, Finset.sum_add_distrib] at *
  omega

theorem total_balance (g : Coloring V) :
    (∑ v, ∑ x, ∑ y, (badWedge g v x y : ℤ)) = ∑ v, ∑ x, ∑ y, slack g v x y := by
  have tri : 3 * total (slack g) = 3 * total (fun v x y => (badWedge g v x y : ℤ)) := by
    rw [← total_three, ← total_three]
    exact congrArg total (funext fun v => funext fun x => funext fun y => cyclic_balance g v x y)
  dsimp only [total] at tri
  omega

end Endpoint

open Endpoint

/-- Signed degree-slack identity for every regular two-coloring. -/
theorem degree_slack_identity {V : Type*} [Fintype V] (g : Coloring V) {b r : ℕ}
    (hb : ∀ v, (neighbors g.blue v).card = b) (hr : ∀ v, (neighbors g.red v).card = r) :
    (∑ v, ((orderedEdges g.blue (g.closed v) : ℤ) - orderedEdges g.red (g.closed v) - 2))
      + (∑ v, ∑ x, ∑ y, (badWedge g v x y : ℤ)) =
      Fintype.card V * ((b : ℤ)*(b+1) - 2*(r+1)) := by
  classical
  rw [total_balance, ← Finset.sum_add_distrib]
  simp only [center_balance g _ (hb _) (hr _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Every endpoint flip graph has exactly one extra unordered blue edge in each closed neighborhood. -/
theorem endpoint_closed_count {V : Type*} [Fintype V] {g : Coloring V} {b r : ℕ}
    (h : IsFlip g b r) (edge : 2*(r+1) = b*(b+1)) (v : V) :
    orderedEdges g.blue (g.closed v) = orderedEdges g.red (g.closed v) + 2 := by
  classical
  have hi := degree_slack_identity g h.blue_degree h.red_degree
  have he : (b : ℤ)*(b+1) = 2*(r+1) := by exact_mod_cast edge.symm
  rw [he, sub_self, mul_zero] at hi
  have hd (x : V) : 0 ≤ (orderedEdges g.blue (g.closed x) : ℤ) -
      orderedEdges g.red (g.closed x) - 2 := by have := h.more_blue x; omega
  have hd' := Finset.sum_nonneg (s := Finset.univ) (fun x _ => hd x)
  have hw : 0 ≤ ∑ v, ∑ x, ∑ y, (badWedge g v x y : ℤ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hz : ∑ x, ((orderedEdges g.blue (g.closed x) : ℤ) -
      orderedEdges g.red (g.closed x) - 2) = 0 := by omega
  have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hd x)).mp hz v (Finset.mem_univ v)
  omega

/-- The total number of ordered bad wedges is bounded by twice the degree slack per vertex. -/
theorem badWedge_bound {V : Type*} [Fintype V] {g : Coloring V} {b r : ℕ} (h : IsFlip g b r) :
    ∑ v, ∑ x, ∑ y, badWedge g v x y ≤
      Fintype.card V * (b*(b+1) - 2*(r+1)) := by
  classical
  have hc : ∑ v, ∑ x, ∑ y, slack g v x y ≤
      ∑ _ : V, ((b : ℤ) * (b+1) - 2*(r+1)) :=
    Finset.sum_le_sum fun v _ => center_bound h v
  rw [← total_balance] at hc
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hc
  have hs : ((b*(b+1) : ℕ) : ℤ) - ((2*(r+1) : ℕ) : ℤ) ≤
    ((b*(b+1) - 2*(r+1) : ℕ) : ℤ) := by omega
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hs
  have hn := hc.trans (Int.mul_le_mul_of_nonneg_left hs (by exact Int.natCast_nonneg _))
  exact_mod_cast hn

/-- At maximum red degree, every blue wedge closes and the red neighbors are independent. -/
theorem rigid_of_endpoint {V : Type*} [Fintype V] {g : Coloring V} {b r : ℕ}
    (h : IsFlip g b r) (edge : 2*(r+1)=b*(b+1)) : Rigid g := by
  classical
  have hz := badWedge_bound h
  simp only [edge, Nat.sub_self, Nat.mul_zero, Nat.le_zero] at hz
  have hn (v x y : V) : badWedge g v x y = 0 := by
    simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_const] at hz
    exact hz v x y
  constructor
  · intro v x y hx hy hne
    by_contra hna
    have hp := hn v x y
    simp [badWedge, hne, hna, hx, hy] at hp
  · intro v x y hx hy hxy
    have hp := hn v x y
    simp [badWedge, hxy, hx, hy] at hp

end FlipGraph
