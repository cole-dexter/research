import SpectrumShell
import MatchingReduction
import SecondaryGap

/-! Reduction of separated bands to triangle counts on the complements of clusters.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In the first two shells, each cluster admits an exact recursion to its induced
complement. A cluster has zero or one exterior edge per vertex; in the second
case the exterior edges form a matching. -/
theorem recursive_shell {r c k η : ℕ} (reg : IsTriangleRegular G r c)
    (large : 128*(k+1)^2<r) (offset : 2*(r.choose 2-c)+η=r*k) (small : η<r)
    (limit : η<2*(k-1) ∨ k≤3) (u : V) :
    let H := cluster (closedRow G) (r+1) u
    let J := (G.induce (H : Set V))ᶜ
    u∈H ∧ ((H.card=r+1+k ∧ (∀ x,J.degree x=k) ∧
        ∀ x,2*(k.choose 2-trianglesAt J x)=η) ∨
      ((∀ x,J.degree x=k-2) ∧ ∀ x,2*((k-2).choose 2-trianglesAt J x)+k=η)) := by
  let S := closedRow G
  let H (v : V) := cluster S (r+1) v
  let a (v : V) := (S v\H v).card
  let f (v : V) := (H v\S v).card
  have sz (v : V) : (S v).card=r+1 := regular_card G reg v
  have self (v : V) : v∈S v := mem_insert_self _ _
  have sym (x y : V) := closedRow_symm G y x
  obtain ⟨eqv,shape⟩ := shell_index_rows sz self sym (regular_rowLoss G reg) offset small large
  have ea (v : V) : a v≤1 := by
    obtain ⟨_,_,hidx,hs⟩ := shape v
    change 2*a v+f v=k at hidx
    change a v*(a v+f v+1)≤η at hs
    rcases limit with near|three
    · by_contra! bad
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le' (show 2≤a v by omega)
      rw [hi] at hidx hs
      have pred : k-1=2*i+3+f v := by omega
      rw [pred] at near
      nlinarith only [hs,near,Nat.zero_le (i*f v),Nat.zero_le (i*i)]
    · omega
  have own (x : V) : x∈H x := mem_cluster.mpr (eqv.refl x)
  obtain ⟨bal,holes,idx,_⟩ := shape u
  change (H u).card+a u=r+1+f u at bal
  change ∀v∈H u,(H u\S v).card=f u at holes
  change 2*a u+f u=k at idx
  refine ⟨own u,?_⟩
  have outer (v : V) (hv : v∈H u) : (S v\H u).card=a u := by
    have p := class_balance (H u) (S v)
    rw [sz v,holes v hv] at p
    omega
  by_cases az : a u=0
  · left
    have fk : f u=k := by omega
    have ins (v : V) (hv : v∈H u) : S v⊆H u :=
      sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp ((outer v hv).trans az))
    obtain ⟨degree,d⟩ := induced_complement_deficit G (H u) reg ins
      (fun x hx => (holes x hx).trans fk)
    refine ⟨by change (H u).card=r+1+k;omega,degree,?_⟩
    intro x
    exact Nat.add_left_cancel ((d x).trans offset.symm)
  · right
    have ao : a u=1 := by have := ea u; omega
    have fk : f u=k-2 := by omega
    have matched (x : V) (hx : x∈H u) (y : V) (hy : y∈S x\H u) :
        H u∩S y={x} := by
      have ym := mem_sdiff.mp hy
      have sub : H u∩S y⊆S y\H y := by
        intro z hz
        obtain ⟨hu,ys⟩ := mem_inter.mp hz
        apply mem_sdiff.mpr ⟨ys,?_⟩
        intro hz
        exact ym.2 (mem_cluster.mpr (eqv.trans (mem_cluster.mp hu) (eqv.symm (mem_cluster.mp hz))))
      have card : (H u∩S y).card≤1 := (card_le_card sub).trans (ea y)
      have center := mem_inter.mpr ⟨hx,(sym x y).mp ym.1⟩
      ext z
      exact ⟨fun h => mem_singleton.mpr ((card_le_one.mp card) z h x center),
        fun h => (mem_singleton.mp h) ▸ center⟩
    obtain ⟨degree,d⟩ := induced_complement_counts G (H u) (fun x hx => (holes x hx).trans fk)
    refine ⟨degree,?_⟩
    intro x
    have alt := matched_complement_identity self sym (fun v _ => sz v) holes
      (fun v hv => (outer v hv).trans ao) matched x.property
    have e0 : missing S (S x.val)=2*(r.choose 2-c) := regular_missing G reg x.val
    rw [e0,show f u+2=k by omega] at alt
    have e := d x
    change missing (antiRows S (H u)) (antiRows S (H u) x.val)=_ at e
    rw [e] at alt
    change 2*((k-2).choose 2-trianglesAt (G.induce ((H u):Set V))ᶜ x)+k=η
    omega

theorem second_offset_gap [Nonempty V] {r c k η : ℕ} (reg : IsTriangleRegular G r c)
    (large : 128*(k+1)^2<r) (offset : 2*(r.choose 2-c)+η=r*k)
    (above : k<η) (below : η<2*(k-1)) : False := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  have small : η<r := by have : 2*(k-1)≤2*k := Nat.mul_le_mul_left _ (Nat.sub_le _ _); nlinarith
  let H := cluster (closedRow G) (r+1) u
  let J := (G.induce (H : Set V))ᶜ
  obtain ⟨mem,loc⟩ := recursive_shell G reg large offset small (Or.inl below) u
  let : Nonempty (H : Set V) := ⟨⟨u,mem⟩⟩
  have self (x : (H : Set V)) : x∈closedRow J x := mem_insert_self _ _
  have sym (x y : (H : Set V)) := closedRow_symm J y x
  rcases loc with ⟨_,deg,form⟩|⟨deg,form⟩
  · have sz (x : (H : Set V)) : (closedRow J x).card=k+1 := (card_closedRow J x).trans (congrArg (·+1) (deg x))
    have budget (x : (H : Set V)) : missing (closedRow J) (closedRow J x)=η :=
      (closedRow_missing J k deg x).trans (form x)
    exact (Nat.not_le.mpr above) (small_budget_le_degree sz self sym budget below)
  · have sz (x : (H : Set V)) : (closedRow J x).card=(k-2)+1 := (card_closedRow J x).trans (congrArg (·+1) (deg x))
    have budget (x : (H : Set V)) : missing (closedRow J) (closedRow J x)=η-k := by
      have e := form x
      have d : missing (closedRow J) (closedRow J x)=2*((k-2).choose 2-trianglesAt J x) :=
        closedRow_missing J (k-2) deg x
      change 2*((k-2).choose 2-trianglesAt J x)+k=η at e
      omega
    have contra := (first_gap_rows sz self sym budget (by omega) (by omega)).1
    omega

end TriangleRegular
