import FlipSlack
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/
namespace FlipGraph
open Finset
variable {V : Type*} [Fintype V] (g : Coloring V)

private noncomputable def flag (P : Prop) : ℕ := by classical exact if P then 1 else 0

private noncomputable def redEntry (v x : V) : ℕ := flag (g.red v x)
private noncomputable def blueClosedEntry (x w : V) : ℕ := flag (w=x ∨ g.blue x w)

private theorem flag_mul_le (P Q : Prop) : flag P * flag Q ≤ flag P := by
  classical by_cases hp : P <;> by_cases hq : Q <;> simp [flag,hp,hq]
private theorem flag_mul_self (P : Prop) : flag P * flag P = flag P := by
  classical by_cases hp : P <;> simp [flag,hp]
private theorem flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  classical by_cases hp : P <;> by_cases hq : Q <;> simp [flag,hp,hq]

private theorem rowFlags (rel : V → V → Prop) (x : V) :
    (∑ y, flag (rel x y)) = (neighbors rel x).card := by
  classical simp only [neighbors,flag,card_filter]

private theorem redRow {b r} (h : IsFlip g b r) (x : V) :
    ∑ y, redEntry g x y = r := (rowFlags g.red x).trans (h.red_degree x)

private theorem redCol {b r} (h : IsFlip g b r) (x : V) :
    ∑ v, redEntry g v x = r := by
  rw [← redRow g h x]
  apply sum_congr rfl
  intro v _
  have eq : g.red v x ↔ g.red x v := ⟨g.red_symm,g.red_symm⟩
  simp only [redEntry,eq]

private theorem blueClosedRow {b r} (h : IsFlip g b r) (x : V) :
    ∑ w, blueClosedEntry g x w = b+1 := by
  classical
  have expand (w) : blueClosedEntry g x w = flag (g.blue x w) + (if w=x then 1 else 0) := by
    by_cases hw : w=x
    · subst w; simp [blueClosedEntry,flag,g.blue_irrefl]
    · simp [blueClosedEntry,flag,hw]
  simp only [expand,sum_add_distrib]
  rw [rowFlags,h.blue_degree]
  simp

/-- Number of red neighbors of v whose closed blue neighborhood contains w. -/
noncomputable def coverMultiplicity (v w : V) : ℕ :=
  ∑ y, redEntry g v y * blueClosedEntry g y w

/-- A red neighbor's closed blue star omits the center. -/
theorem coverMultiplicity_self (v : V) : coverMultiplicity g v v = 0 := by
  classical
  unfold coverMultiplicity
  apply sum_eq_zero
  intro y _
  simp only [redEntry,blueClosedEntry,flag]
  by_cases hr : g.red v y
  · have hne : v ≠ y := by rintro rfl; exact g.red_irrefl v hr
    have hnb : ¬g.blue y v := fun h => g.disjoint (g.blue_symm h) hr
    simp [hne,hnb]
  · simp [hr]

theorem totalMultiplicity {b r} (h : IsFlip g b r) (v : V) :
    ∑ w, coverMultiplicity g v w = r*(b+1) := by
  simp only [coverMultiplicity]
  rw [sum_comm]
  simp_rw [← mul_sum,blueClosedRow g h]
  rw [← sum_mul,redRow g h]

private noncomputable def redCommon (x y : V) : ℕ :=
  ∑ v, redEntry g v x * redEntry g v y

private noncomputable def blueCommon (x y : V) : ℕ :=
  ∑ w, blueClosedEntry g x w * blueClosedEntry g y w

private theorem redCommon_le {b r} (h : IsFlip g b r) (x y : V) : redCommon g x y ≤ r := by
  rw [← redCol g h x]
  exact sum_le_sum (fun _ _ => flag_mul_le ..)

private theorem blueCommon_le {b r} (h : IsFlip g b r) (x y : V) : blueCommon g x y ≤ b+1 := by
  rw [← blueClosedRow g h x]
  exact sum_le_sum (fun _ _ => flag_mul_le ..)

private theorem pairBound [DecidableEq V] {b r} (h : IsFlip g b r) (hbr : b<r) (x y : V) :
    redCommon g x y * blueCommon g x y ≤
      (if x=y then r*(b+1) else 0) + r*∑ v, badWedge g v x y := by
  classical
  by_cases eq : x=y
  · subst y
    simp only [if_true]
    exact (Nat.mul_le_mul (redCommon_le g h x x) (blueCommon_le g h x x)).trans (Nat.le_add_right ..)
  · simp only [if_neg eq,zero_add]
    by_cases ha : g.adj x y
    · have counts : ∑ v, badWedge g v x y = redCommon g x y := by
        apply sum_congr rfl
        intro v _
        simp only [badWedge,ha,not_true_eq_false,false_and,and_false,if_false,zero_add,true_and]
        by_cases hx : g.red v x <;> simp [redEntry,flag,hx]
      rw [counts,mul_comm r]
      exact Nat.mul_le_mul_left _ ((blueCommon_le g h x y).trans hbr)
    · have counts : ∑ v, badWedge g v x y = blueCommon g x y := by
        apply sum_congr rfl
        intro v _
        have nx : ¬g.blue x y := fun hxy => ha (Or.inl hxy)
        have ny : ¬g.blue y x := fun hyx => nx (g.blue_symm hyx)
        by_cases ex : v=x
        · subst v; simp [badWedge,blueClosedEntry,flag,eq,ha,nx,ny,g.blue_irrefl]
        by_cases ey : v=y
        · subst v; simp [badWedge,blueClosedEntry,flag,ex,ha,nx,ny,g.blue_irrefl]
        have e1 : g.blue x v ↔ g.blue v x := ⟨g.blue_symm,g.blue_symm⟩
        have e2 : g.blue y v ↔ g.blue v y := ⟨g.blue_symm,g.blue_symm⟩
        have good : (x ≠ y) = True := propext ⟨fun _ => trivial,fun _ => eq⟩
        simp only [badWedge,good,ha,not_false_eq_true,true_and,false_and,if_false,add_zero,
          blueClosedEntry,ex,ey,false_or,e1,e2]
        by_cases hx : g.blue v x <;> simp [flag,hx]
      rw [counts]
      exact Nat.mul_le_mul_right _ (redCommon_le g h x y)


private theorem energy_identity :
    (∑ v, ∑ w, (coverMultiplicity g v w)^2) =
      ∑ x, ∑ y, redCommon g x y * blueCommon g x y := by
  classical
  let term (vw xy : V×V) :=
    redEntry g vw.1 xy.1 * blueClosedEntry g xy.1 vw.2 *
      (redEntry g vw.1 xy.2 * blueClosedEntry g xy.2 vw.2)
  have perm : (∑ vw, ∑ xy, term vw xy) = ∑ xy, ∑ vw, term vw xy := sum_comm
  simp only [Fintype.sum_prod_type] at perm
  unfold coverMultiplicity redCommon blueCommon
  simp_rw [pow_two,sum_mul,mul_sum]
  calc
    _ = ∑ v, ∑ w, ∑ x, ∑ y, term (v,w) (x,y) := rfl
    _ = ∑ x, ∑ y, ∑ v, ∑ w, term (v,w) (x,y) := perm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro w _
      dsimp [term]
      ring

theorem energy_upper {b r} (h : IsFlip g b r) (hbr : b<r) :
    (∑ v, ∑ w, (coverMultiplicity g v w)^2) ≤
      Fintype.card V*(r*(b+1)) + r*∑ v, ∑ x, ∑ y, badWedge g v x y := by
  classical
  rw [energy_identity]
  calc
    _ ≤ ∑ x, ∑ y, ((if x=y then r*(b+1) else 0) + r*∑ v, badWedge g v x y) :=
      sum_le_sum (fun x _ => sum_le_sum (fun y _ => pairBound g h hbr x y))
    _ = _ := by
      simp_rw [sum_add_distrib]
      apply congrArg₂ (·+·)
      · simp
      · simp_rw [← mul_sum]
        let both (xy : V×V) (v : V) := badWedge g v xy.1 xy.2
        have perm : (∑ xy, ∑ v, both xy v) = ∑ v, ∑ xy, both xy v := sum_comm
        exact congrArg (r*·) (by simpa only [Fintype.sum_prod_type,both] using perm)

private theorem energy_lower [Nonempty V] {b r} (h : IsFlip g b r) :
    (r*(b+1))^2 ≤ ∑ v, ∑ w, (coverMultiplicity g v w)^2 := by
  classical
  have cs (v : V) : (r*(b+1))^2 ≤ Fintype.card V * ∑ w, (coverMultiplicity g v w)^2 := by
    have hc := sum_mul_sq_le_sq_mul_sq (R := ℕ) univ (fun _ : V => 1) (coverMultiplicity g v)
    simpa [totalMultiplicity g h] using hc
  have hc := sum_le_sum (s := (univ : Finset V)) (fun v _ => cs v)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hc
  exact Nat.le_of_mul_le_mul_left hc Fintype.card_pos

/-- A uniform order lower bound from the multiplicities of the blue neighborhoods
around each vertex's red neighbors. Both sides are expressed as integers. -/
theorem uniform_order_lower [Nonempty V] {b r : ℕ} (h : IsFlip g b r) (hbr : b<r) :
    r*(b+1)^2 ≤ Fintype.card V * (b+1 + (b*(b+1)-2*(r+1))) := by
  have lo := energy_lower g h
  have hi := energy_upper g h hbr
  have slack := Nat.mul_le_mul_left r (badWedge_bound h)
  have total : (r*(b+1))^2 ≤
      Fintype.card V*(r*(b+1)) + r*(Fintype.card V*(b*(b+1)-2*(r+1))) :=
    lo.trans (hi.trans (Nat.add_le_add_left slack _))
  apply Nat.le_of_mul_le_mul_left (c := r) _ (by omega)
  calc
    r*(r*(b+1)^2) = (r*(b+1))^2 := by ring
    _ ≤ _ := total
    _ = _ := by ring


/-- First-order inclusion-exclusion gives a complementary bound close to the maximal red degree. -/
theorem bonferroni_order_lower [Nonempty V] {b r : ℕ} (h : IsFlip g b r) (hbr : b<r) :
    2*r*(b+1) ≤ 2*Fintype.card V + r*(b*(b+1)-2*(r+1)) := by
  classical
  have elementary (z : ℕ) : 3*z ≤ z^2+2 := by
    cases z with
    | zero => decide
    | succ z =>
      cases z with
      | zero => decide
      | succ z => nlinarith
  have all : (∑ v, ∑ w, 3*coverMultiplicity g v w) ≤
      ∑ v, ∑ w, ((coverMultiplicity g v w)^2+2) :=
    sum_le_sum (fun v _ => sum_le_sum (fun w _ => elementary _))
  simp_rw [← mul_sum,totalMultiplicity g h,sum_add_distrib] at all
  simp only [sum_const,card_univ,nsmul_eq_mul] at all
  have high := energy_upper g h hbr
  have slack := Nat.mul_le_mul_left r (badWedge_bound h)
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) _ Fintype.card_pos
  nlinarith only [all,high,slack]

end FlipGraph

namespace FlipGraph
open Finset
variable {V : Type*} [Fintype V] (g : Coloring V)

/-- For integer cover multiplicities, consecutive integer values j,j+1
give a family of lower bounds on the order of a flip graph. -/
theorem integer_moment_order_lower [Nonempty V] {b r : ℕ} (h : IsFlip g b r)
    (hbr : b<r) (j : ℕ) :
    2*j*r*(b+1) ≤ j*(j+1)*Fintype.card V + r*(b*(b+1)-2*(r+1)) := by
  classical
  have elementary (z : ℕ) : (2*j+1)*z ≤ z^2+j*(j+1) := by
    by_cases h : z≤j
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
      rw [ha]; nlinarith
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show j+1≤z by omega)
      rw [ha]; nlinarith
  have summed : (∑ v, ∑ w, (2*j+1)*coverMultiplicity g v w) ≤
      ∑ v, ∑ w, ((coverMultiplicity g v w)^2+j*(j+1)) :=
    sum_le_sum (fun v _ => sum_le_sum (fun w _ => elementary _))
  simp_rw [← mul_sum,totalMultiplicity g h,sum_add_distrib] at summed
  simp only [sum_const,card_univ,nsmul_eq_mul] at summed
  have high := energy_upper g h hbr
  have slack := Nat.mul_le_mul_left r (badWedge_bound h)
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) _ Fintype.card_pos
  nlinarith only [summed,high,slack]

end FlipGraph
