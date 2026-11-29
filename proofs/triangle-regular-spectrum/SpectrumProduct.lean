import TriangleGraph
import Mathlib.Tactic.Ring

/-! Cartesian products of complete graphs realize the deficits ab.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.Product
open Finset SimpleGraph
abbrev Vertex (a b : ℕ) := Fin (a+1) × Fin (b+1)

/-- Rook adjacency on a rectangle: this is K_{a+1} square K_{b+1}. -/
def graph (a b : ℕ) : SimpleGraph (Vertex a b) where
  Adj x y := (x.1=y.1 ∧ x.2≠y.2) ∨ (x.1≠y.1 ∧ x.2=y.2)
  symm := ⟨fun _ _ h => h.elim (fun ⟨p,q⟩ => Or.inl ⟨p.symm,q.symm⟩) (fun ⟨p,q⟩ => Or.inr ⟨p.symm,q.symm⟩)⟩
  loopless := ⟨fun _ h => by simp at h⟩

instance (a b : ℕ) : DecidableRel (graph a b).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private def hor {a b : ℕ} (v : Vertex a b) : Finset (Vertex a b) :=
  (univ.erase v.2).image (fun j => (v.1,j))
private def ver {a b : ℕ} (v : Vertex a b) : Finset (Vertex a b) :=
  (univ.erase v.1).image (fun i => (i,v.2))
@[simp] private theorem mem_hor {a b : ℕ} (v w : Vertex a b) : w∈hor v ↔ v.1=w.1 ∧ v.2≠w.2 := by
  rcases w with ⟨i,j⟩
  simp [hor,eq_comm, and_comm]
@[simp] private theorem mem_ver {a b : ℕ} (v w : Vertex a b) : w∈ver v ↔ v.1≠w.1 ∧ v.2=w.2 := by
  rcases w with ⟨i,j⟩
  simp [ver,eq_comm, and_comm]

@[simp] private theorem hor_card {a b : ℕ} (v : Vertex a b) : (hor v).card=b := by
  rw [hor,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp
@[simp] private theorem ver_card {a b : ℕ} (v : Vertex a b) : (ver v).card=a := by
  rw [ver,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

private theorem adj_at {a b : ℕ} (v : Vertex a b) :
    (graph a b).neighborFinset v = hor v ∪ ver v := by
  ext w
  rw [SimpleGraph.mem_neighborFinset,mem_union,mem_hor,mem_ver]
  rfl
private theorem disj {a b : ℕ} (v : Vertex a b) : Disjoint (hor v) (ver v) := by
  apply Finset.disjoint_left.mpr
  intro w hh hv
  exact ((mem_ver ..).mp hv).1 ((mem_hor ..).mp hh).1

theorem degree_eq {a b : ℕ} (v : Vertex a b) : (graph a b).degree v=a+b := by
  change ((graph a b).neighborFinset v).card=a+b
  rw [adj_at,card_union_of_disjoint (disj _),hor_card,ver_card,Nat.add_comm]

private theorem common_hor {a b : ℕ} (v w : Vertex a b) (hw : w∈hor v) :
    ((graph a b).neighborFinset w ∩ (graph a b).neighborFinset v).card=b-1 := by
  have h := (mem_hor ..).mp hw
  have eq : (graph a b).neighborFinset w ∩ (graph a b).neighborFinset v = (hor v).erase w := by
    ext x
    simp only [adj_at,mem_inter,mem_union,mem_hor,mem_ver,mem_erase]
    have pair : x=w ↔ x.1=w.1 ∧ x.2=w.2 := Prod.ext_iff
    grind
  rw [eq,card_erase_of_mem hw,hor_card]

private theorem common_ver {a b : ℕ} (v w : Vertex a b) (hw : w∈ver v) :
    ((graph a b).neighborFinset w ∩ (graph a b).neighborFinset v).card=a-1 := by
  have h := (mem_ver ..).mp hw
  have eq : (graph a b).neighborFinset w ∩ (graph a b).neighborFinset v = (ver v).erase w := by
    ext x
    simp only [adj_at,mem_inter,mem_union,mem_hor,mem_ver,mem_erase]
    have pair : x=w ↔ x.1=w.1 ∧ x.2=w.2 := Prod.ext_iff
    grind
  rw [eq,card_erase_of_mem hw,ver_card]

private theorem twice_choose (n : ℕ) : 2*n.choose 2 = n*(n-1) := by
  cases n with
  | zero => decide
  | succ m =>
    have h := Nat.add_one_mul_choose_eq m 1
    simp only [Nat.choose_one_right] at h
    change 2*(m+1).choose 2=(m+1)*m
    simpa only [Nat.mul_comm _ 2] using h.symm

theorem triangles_eq {a b : ℕ} (v : Vertex a b) :
    trianglesAt (graph a b) v = a.choose 2 + b.choose 2 := by
  have h := sum_common (graph a b) v
  conv_lhs at h => arg 1; rw [adj_at v]
  rw [sum_union (disj v)] at h
  have H := sum_congr rfl (common_hor v)
  have V := sum_congr rfl (common_ver v)
  rw [H,V] at h
  simp only [sum_const,Nat.nsmul_eq_mul,hor_card,ver_card] at h
  nlinarith only [h,twice_choose a,twice_choose b]

theorem triangle_regular_product (a b : ℕ) :
    IsTriangleRegular (graph a b) (a+b) (a.choose 2+b.choose 2) :=
  ⟨degree_eq,triangles_eq⟩

theorem product_deficit (a b : ℕ) :
    a.choose 2+b.choose 2+a*b = (a+b).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ a b,Nat.choose_succ_succ b 1,Nat.choose_succ_succ (a+b) 1,Nat.mul_succ]
    simp only [show Nat.succ 1=2 by rfl,Nat.choose_one_right] at *
    omega

theorem product_realizes (r k : ℕ) (hk : k≤r) :
    IsTriangleRegular (graph k (r-k)) r (r.choose 2-k*(r-k)) := by
  have deg : k+(r-k)=r := by omega
  have deficit := product_deficit k (r-k)
  rw [deg] at deficit
  have c : r.choose 2-k*(r-k)=k.choose 2 + (r-k).choose 2 := by omega
  rw [c]
  simpa only [deg] using triangle_regular_product k (r-k)

#print axioms product_realizes
#print axioms triangle_regular_product
end TriangleRegular.Product
