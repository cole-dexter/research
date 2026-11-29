import SpectrumProduct
import SpectrumTuran

/-! Connected rectangular rook graphs that share both local parameters with balanced Turán
graphs of different orders. Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open SimpleGraph

private theorem rook_connected (a b : ℕ) : (Product.graph a b).Connected := by
  constructor
  intro u v
  let w : Product.Vertex a b := (u.1,v.2)
  have first : (Product.graph a b).Reachable u w := by
    by_cases eq : u.2=v.2
    · have ident : u=w := Prod.ext rfl eq
      rw [ident]
    · exact (show (Product.graph a b).Adj u w from Or.inl ⟨rfl,eq⟩).reachable
  have last : (Product.graph a b).Reachable w v := by
    by_cases eq : u.1=v.1
    · have ident : w=v := Prod.ext eq rfl
      rw [ident]
    · exact (show (Product.graph a b).Adj w v from Or.inr ⟨eq,rfl⟩).reachable
  exact first.trans last

/-- For each `s ≥ 2`, a connected rectangular rook graph and the graph with `s+1` equal
parts of size `2*s` have identical vertex degrees and triangle counts but different orders. -/
theorem turan_rook_collision (s : ℕ) (hs : 2≤s) :
    let R := Product.graph s (s*(2*s-1))
    let T := completeEquipartiteGraph (s+1) (2*s)
    R.Connected ∧ T.Connected ∧ IsTriangleRegular R (2*s^2) (s.choose 2*(2*s)^2) ∧
    IsTriangleRegular T (2*s^2) (s.choose 2*(2*s)^2) ∧ ¬Nonempty (R ≃g T) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' hs
  let s := u+2
  change (Product.graph s (s*(2*s-1))).Connected ∧ _
  have pred : 2*s-1=2*u+3 := by dsimp [s]; omega
  have reg := Product.triangle_regular_product s (s*(2*s-1))
  have deg : s+s*(2*s-1)=2*s^2 := by rw [pred]; dsimp [s]; ring
  have twice (j : ℕ) : 2*j.choose 2=j*(j-1) := by
    rw [Nat.choose_two_right,mul_comm 2]
    exact Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self j)
  have bs : s*(2*s-1)-1 = 2*u^2+7*u+5 := by rw [pred]; dsimp [s]; ring_nf; omega
  have counts : s.choose 2 + (s*(2*s-1)).choose 2=s.choose 2*(2*s)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [Nat.mul_add,←Nat.mul_assoc 2,twice,twice,bs,pred]
    have sp : s-1=u+1 := by dsimp [s]
    rw [sp]; dsimp [s]; ring
  rw [deg,counts] at reg
  have tur := balanced_turan_parameters (u+1) (2*u+3)
  have dk : 2*u+3+1=2*s := by dsimp [s]; omega
  rw [dk] at tur
  change IsTriangleRegular (completeEquipartiteGraph (s+1) (2*s)) (s*(2*s)) (s.choose 2*(2*s)^2) at tur
  rw [show s*(2*s)=2*s^2 by ring] at tur
  have tcon : (completeEquipartiteGraph (s+1) (2*s)).Connected := by
    constructor
    intro x y
    by_cases diff : x.1≠y.1
    · exact (show (completeEquipartiteGraph (s+1) (2*s)).Adj x y from diff).reachable
    · have same := not_ne_iff.mp diff
      let zero : Fin (s+1) := ⟨0,by omega⟩
      let one : Fin (s+1) := ⟨1,by dsimp [s]; omega⟩
      let z : Fin (s+1) × Fin (2*s) := (if x.1=zero then one else zero, x.2)
      have zdiff : x.1≠z.1 := by
        by_cases eq : x.1=zero
        · simp [z,eq,zero,one]
        · simp [z,eq]
      exact (show (completeEquipartiteGraph (s+1) (2*s)).Adj x z from zdiff).reachable.trans
        (show (completeEquipartiteGraph (s+1) (2*s)).Adj z y from
          (show z.1≠y.1 by rw [←same]; exact Ne.symm zdiff)).reachable
  refine ⟨rook_connected _ _,tcon,reg,tur,?_⟩
  rintro ⟨iso⟩
  have card := Fintype.card_congr iso.toEquiv
  change Fintype.card (Fin (s+1) × Fin (s*(2*s-1)+1)) = Fintype.card (Fin (s+1) × Fin (2*s)) at card
  simp only [Fintype.card_prod,Fintype.card_fin] at card
  have same := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos s) card
  rw [pred] at same
  dsimp [s] at same
  nlinarith

#print axioms turan_rook_collision
end TriangleRegular
