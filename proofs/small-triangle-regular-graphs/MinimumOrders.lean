import CubicTwo
import SpectrumInducedComplement

/-! Sharp lower bounds on the orders of the three explicit triangle-regular graphs.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.Small
open SimpleGraph
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem deficit_bound {r c : ℕ} (reg : IsTriangleRegular G r c) :
    2*(r.choose 2-c) ≤ r*(Fintype.card V-r-1) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  have hn := G.degree_lt_card_verts u
  rw [reg.degree_eq] at hn
  have size : Fintype.card V=r+(Fintype.card V-r-1)+1 := by omega
  have d := (complement_deficit G reg size).2 u
  omega

theorem order_9_17 (reg : IsTriangleRegular G 9 17) : 18≤Fintype.card V := by
  have arith := order_arithmetic G inferInstance reg
  have bound := deficit_bound G reg
  change 38≤9*(Fintype.card V-9-1) at bound
  omega

theorem order_10_23 (reg : IsTriangleRegular G 10 23) : 18≤Fintype.card V := by
  have arith := order_arithmetic G inferInstance reg
  have bound := deficit_bound G reg
  change 44≤10*(Fintype.card V-10-1) at bound
  omega

theorem order_9_23 (reg : IsTriangleRegular G 9 23) : 18≤Fintype.card V := by
  have arith := order_arithmetic G inferInstance reg
  have bound := deficit_bound G reg
  change 26≤9*(Fintype.card V-9-1) at bound
  omega

theorem order_8_17 (reg : IsTriangleRegular G 8 17) : 15≤Fintype.card V := by
  have arith := order_arithmetic G inferInstance reg
  have bound := deficit_bound G reg
  change 22≤8*(Fintype.card V-8-1) at bound
  by_contra! small
  have exactSize : Fintype.card V=8+3+1 := by omega
  obtain ⟨deg,d⟩ := complement_deficit G reg exactSize
  apply no_cubic_two Gᶜ inferInstance
  refine ⟨deg,?_⟩
  intro v
  have h := d v
  change 22+2*(3-trianglesAt Gᶜ v)=24 at h
  omega

#print axioms order_8_17
#print axioms order_9_17
#print axioms order_10_23
end TriangleRegular.Small
