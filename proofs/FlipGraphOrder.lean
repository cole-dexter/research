import FlipMinimum
import FlipConverse
import FlipOverlap
import FlipTwoSide
import FlipParameters
import FlipSmallLower
import FlipFourteen

/-!
# Minimum order of two-colour flip graphs

Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.
-/
namespace FlipGraph

/-- Minimum number of vertices of a nonempty realization, with value zero when no
realization exists. -/
noncomputable def minOrder (b r : ℕ) : ℕ := by
  classical exact if h : ∃ n, n ∈ realizationOrders b r then Nat.find h else 0

theorem least_minOrder {b r : ℕ} (hn : ∃ n, n ∈ realizationOrders b r) :
    IsLeast (realizationOrders b r) (minOrder b r) := by
  classical
  simp only [minOrder,dif_pos hn]
  exact ⟨Nat.find_spec hn,fun _ h => Nat.find_min' hn h⟩

/-- The integer form of the upper and lower bounds throughout the full range. -/
theorem minimum_order_bounds (b r : ℕ) (hb : 3≤b) (hr : b<r) (admissible : r<(b+1).choose 2) :
    let δ := (b+1).choose 2 - (r+1)
    r*(b+1)^2 ≤ minOrder b r * (b+1+2*δ) ∧
    minOrder b r * (b+1+2*δ) ≤ 48*r*(b+1)^2 := by
  let δ := (b+1).choose 2 - (r+1)
  change _ ≤ _ * (b+1+2*δ) ∧ _ * (b+1+2*δ) ≤ _
  have ch : (b+1)*b = (b+1).choose 2 *2 := by simpa using Nat.add_one_mul_choose_eq b 1
  rw [Nat.mul_comm (b+1)] at ch
  have fact : b*(b+1)=2*(r+1)+2*δ := by dsimp [δ]; omega
  have fit : 2*(r+1) ≤ b*(b+1) := by omega
  have small := realization_upper (by omega : 1≤b) fit
  have least := least_minOrder (b:=b) (r:=r) ⟨_,small⟩
  constructor
  · obtain ⟨V,f,ne,g,h,eq⟩ := least.1
    let := f
    let := ne
    have lower := uniform_order_lower g h hr
    rw [eq, show b*(b+1)-2*(r+1)=2*δ by omega] at lower
    exact lower
  · by_cases short : δ<2*b
    · exact (Nat.mul_le_mul_right _ (least.2 small)).trans (by
        simpa only [Nat.mul_comm (r+1) (b+1)] using small_slack_order b r δ hb hr short)
    · have hδ : 2*δ≤b*b := by rw [Nat.mul_succ] at fact; omega
      obtain ⟨m,k,t,hm,hk,ht,he,base,hd,cap,loss,size⟩ :=
        large_slack_parameters b r δ hb hr (by omega) hδ
      have total : t*m=(t-1)*m+m := by
        conv_lhs => rw [show t=t-1+1 by omega]
        rw [Nat.add_mul,Nat.one_mul]
      have missing : t*m-b-1=m-1+((t-1)*m-b) := by omega
      obtain ⟨g,game⟩ := exists_twoSide_flip k t m b r hk he ht hm base hd.le cap
        (by rw [missing]; omega)
      let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
      let : Nonempty (Fin t) := ⟨⟨0,by omega⟩⟩
      let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
      have realization : 2*k*t*m ∈ realizationOrders b r :=
        ⟨TwoSide.Vertex (Fin k) (Fin t) (Fin m),inferInstance,inferInstance,g,game,TwoSide.order k t m⟩
      exact (Nat.mul_le_mul_right _ (least.2 realization)).trans size

/-- Every realization meets the lower estimate. Some nonempty finite graph
realizes the upper estimate. -/
theorem realization_order_bounds (b r : ℕ) (hb : 3≤b) (hr : b<r)
    (admissible : r<(b+1).choose 2) :
    let δ := (b+1).choose 2-(r+1)
    (∀ n ∈ realizationOrders b r, r*(b+1)^2 ≤ n*(b+1+2*δ)) ∧
    (∃ n ∈ realizationOrders b r, n*(b+1+2*δ) ≤ 48*r*(b+1)^2) := by
  let δ := (b+1).choose 2-(r+1)
  change (∀ n ∈ _, _ ≤ n*(b+1+2*δ)) ∧ ∃ n ∈ _, n*(b+1+2*δ) ≤ _
  have ch : (b+1)*b=(b+1).choose 2*2 := by simpa using Nat.add_one_mul_choose_eq b 1
  have h := realization_upper (b:=b) (r:=r) (by omega) (by rw [Nat.mul_comm b]; omega)
  have least := least_minOrder ⟨_,h⟩
  obtain ⟨lo,hi⟩ := minimum_order_bounds b r hb hr admissible
  exact ⟨fun n hn => lo.trans (Nat.mul_le_mul_right _ (least.2 hn)), ⟨_,least.1,hi⟩⟩

theorem minimum_order_at_maximum (b : ℕ) (hb : 3≤b) :
    minOrder b ((b+1).choose 2 - 1) = (b+1)*(b+1).choose 2 := by
  have bound := endpoint_minimum_choose b hb
  exact (least_minOrder ⟨_,bound.1⟩).unique bound

/-- A fourteen-vertex dihedral witness attains the universal lower bound at
the smallest admissible degree pair. -/
theorem least_three_four : IsLeast (realizationOrders 3 4) 14 := by
  constructor
  · exact ⟨Fin 14, inferInstance, inferInstance, SmallOrder.fourteen,
      SmallOrder.fourteen_is_flip, Fintype.card_fin 14⟩
  · rintro n ⟨V,f,ne,g,h,rfl⟩
    let := f
    let := ne
    exact order_at_least_fourteen g h

theorem minimum_order_three_four : minOrder 3 4 = 14 :=
  (least_minOrder ⟨_,least_three_four.1⟩).unique least_three_four

#print axioms least_three_four
#print axioms minimum_order_three_four
#print axioms minimum_order_bounds
#print axioms realization_order_bounds
#print axioms minimum_order_at_maximum
#print axioms equality_characterization
#print axioms matching_system_isFlip
#print axioms more_blue_iff

end FlipGraph
