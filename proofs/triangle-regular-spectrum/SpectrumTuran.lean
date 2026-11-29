import SpectrumRecognition

/-! A parameter-by-parameter characterization of balanced Turán graphs by degree and triangle
count, for sufficiently many parts relative to part size.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open Finset SimpleGraph

private theorem twice_choose_two (n : ℕ) : 2*n.choose 2 = n*(n-1) := by
  rw [Nat.choose_two_right,mul_comm 2]
  exact Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)

/-- The center equation for `a+2` parts of size `k+1`. -/
theorem equipartite_center (a k : ℕ) :
    2*(((a+1)*(k+1)).choose 2-(a+1).choose 2*(k+1)^2) = ((a+1)*(k+1))*k := by
  let r := (a+1)*(k+1)
  have before : r-1=a*(k+1)+k := by dsimp [r]; rw [Nat.add_mul]; omega
  have add : 2*r.choose 2=2*((a+1).choose 2*(k+1)^2)+r*k := by
    rw [twice_choose_two,before,←Nat.mul_assoc 2,twice_choose_two,Nat.add_sub_cancel]
    dsimp only [r]; ring
  change 2*(r.choose 2-(a+1).choose 2*(k+1)^2)=r*k
  omega

theorem balanced_turan_parameters (a k : ℕ) : IsTriangleRegular
    (completeEquipartiteGraph (a+2) (k+1)) ((a+1)*(k+1)) ((a+1).choose 2*(k+1)^2) := by
  let T := completeEquipartiteGraph (a+2) (k+1)
  have degree (v : Fin (a+2) × Fin (k+1)) : T.degree v=(a+1)*(k+1) :=
    degree_completeEquipartiteGraph v
  refine ⟨degree,?_⟩
  intro v
  have common (u : Fin (a+2) × Fin (k+1)) (h : u∈T.neighborFinset v) :
      (T.neighborFinset u ∩ T.neighborFinset v).card=a*(k+1) := by
    have ne : v.1≠u.1 := (T.mem_neighborFinset _ _).mp h
    have ident : T.neighborFinset u ∩ T.neighborFinset v =
        ((univ.erase u.1).erase v.1) ×ˢ (univ : Finset (Fin (k+1))) := by
      ext x
      simp only [mem_inter,mem_neighborFinset,mem_product,mem_erase,mem_univ,and_true,
        completeEquipartiteGraph_adj,T]
      tauto
    have mem : v.1∈univ.erase u.1 := by simp [ne]
    rw [ident,card_product,card_erase_of_mem mem,card_erase_of_mem (mem_univ _),
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]; rfl
  have total := sum_common T v
  rw [Finset.sum_congr rfl common,Finset.sum_const,smul_eq_mul,card_neighborFinset_eq_degree,degree] at total
  have twice : 2*(((a+1).choose 2)*(k+1)^2) = (a+1)*(k+1)*(a*(k+1)) := by
    rw [←Nat.mul_assoc 2,twice_choose_two,Nat.add_sub_cancel]; ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (total.symm.trans twice.symm)

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {J : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel J.Adj]

omit [DecidableEq V] [DecidableEq W] in
theorem trianglesAt_iso (e : G ≃g J) (v : V) : trianglesAt G v = trianglesAt J (e v) := by
  classical
  let S := (G.neighborFinset v : Set V)
  let U := (J.neighborFinset (e v) : Set W)
  have maps : Set.BijOn e S U := by
    refine ⟨?_,e.injective.injOn,?_⟩
    · intro x hx
      exact (J.mem_neighborFinset _ _).mpr (e.map_rel_iff.mpr ((G.mem_neighborFinset _ _).mp hx))
    · intro y hy
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨x,(G.mem_neighborFinset _ _).mpr (e.map_rel_iff.mp ((J.mem_neighborFinset _ _).mp hy)),rfl⟩
  exact (e.induce maps).card_edgeFinset_eq

/-- Every connected graph with the indicated two local parameters is exactly the balanced
complete multipartite graph, with a converse and an explicit degree threshold. -/
theorem connected_recognition_iff (a k : ℕ) (connected : G.Connected)
    (large : 128*(k+1)^2 < (a+1)*(k+1)) :
    IsTriangleRegular G ((a+1)*(k+1)) ((a+1).choose 2*(k+1)^2) ↔
      Nonempty (G ≃g completeEquipartiteGraph (a+2) (k+1)) := by
  constructor
  · intro regular
    obtain ⟨eq,shape⟩ := center_row_structure G regular (equipartite_center a k) large
    obtain ⟨m,_,⟨iso⟩⟩ := connected_equipartite G _ k eq shape connected
    obtain ⟨v⟩ := connected.nonempty
    have degree := iso.degree_eq v
    rw [degree_completeEquipartiteGraph,regular.degree_eq] at degree
    have pred : m-1=a+1 := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) degree
    have pos := (iso v).1.isLt
    have same : m=a+2 := by omega
    subst m
    exact ⟨iso⟩
  · rintro ⟨iso⟩
    have canonical := balanced_turan_parameters a k
    exact ⟨fun v => (iso.degree_eq v).symm.trans (canonical.degree_eq _),
      fun v => (trianglesAt_iso iso v).trans (canonical.triangles_eq _)⟩

/-- At a realizable center, the part size divides the degree, and the exact component order
and the number of parts follow from the two local parameters. -/
theorem center_components_exact {r c k : ℕ} (regular : IsTriangleRegular G r c)
    (center : 2*(r.choose 2-c)=r*k) (large : 128*(k+1)^2<r) (u : V) :
    (k+1)∣r ∧ Nonempty (G.induce {v | G.Reachable u v} ≃g
      completeEquipartiteGraph (r/(k+1)+1) (k+1)) := by
  obtain ⟨eq,shape⟩ := center_row_structure G regular center large
  let H := cluster (closedRow G) (r+1) u
  obtain ⟨m,card,⟨iso⟩⟩ := equipartite_cluster G (r+1) k eq shape u
  have hc : H.card=r+k+1 := by
    obtain ⟨subset,holes,_⟩ := shape u
    have count := card_sdiff_add_card_eq_card subset
    rw [holes,card_closedRow,regular.degree_eq] at count
    dsimp only [H]; omega
  change H.card=m*(k+1) at card
  have ident : ({v | G.Reachable u v} : Set V) = (H : Set V) := by
    ext v; exact reachable_iff_cluster G (r+1) k eq shape u v
  rw [ident]
  cases m with
  | zero => simp only [Nat.zero_mul] at card; omega
  | succ j =>
    rw [Nat.succ_mul] at card
    have factor : r=j*(k+1) := by omega
    have quotient : r/(k+1)=j := by rw [factor,Nat.mul_div_cancel _ (Nat.succ_pos k)]
    rw [quotient]
    exact ⟨⟨j,by rw [factor,Nat.mul_comm]⟩,⟨iso⟩⟩

/-- The order of a single spectral cluster forces the whole graph to be connected. -/
theorem connected_of_center_order {r c k : ℕ} (regular : IsTriangleRegular G r c)
    (center : 2*(r.choose 2-c)=r*k) (large : 128*(k+1)^2<r)
    (order : Fintype.card V=r+k+1) : G.Connected := by
  obtain ⟨eq,shape⟩ := center_row_structure G regular center large
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  intro u v
  apply (reachable_iff_cluster G (r+1) k eq shape u v).mpr
  obtain ⟨subset,holes,_⟩ := shape u
  have count := card_sdiff_add_card_eq_card subset
  rw [holes,card_closedRow,regular.degree_eq] at count
  have full : cluster (closedRow G) (r+1) u=univ := eq_univ_of_card _ (by omega)
  rw [full]; exact mem_univ _

/-- Fixed-order Turán recognition, with no connectivity hypothesis. The number of parts is
`a+2`, their size is `k+1`, and the sufficient condition is `128*(k+1)<a+1`. -/
theorem fixed_order_turan_recognition (a k : ℕ) (order : Fintype.card V=(a+2)*(k+1))
    (many_parts : 128*(k+1)<a+1) :
    IsTriangleRegular G ((a+1)*(k+1)) ((a+1).choose 2*(k+1)^2) ↔
      Nonempty (G ≃g turanGraph ((a+2)*(k+1)) (a+2)) := by
  have large : 128*(k+1)^2 < (a+1)*(k+1) := by
    simpa only [pow_two,mul_assoc] using Nat.mul_lt_mul_of_pos_right many_parts (Nat.succ_pos k)
  constructor
  · intro regular
    have size : Fintype.card V=(a+1)*(k+1)+k+1 := by rw [order]; ring
    have connected := connected_of_center_order regular (equipartite_center a k) large size
    obtain ⟨iso⟩ := (connected_recognition_iff a k connected large).mp regular
    exact ⟨iso.trans completeEquipartiteGraph.turanGraph⟩
  · rintro ⟨iso⟩
    let e : G ≃g completeEquipartiteGraph (a+2) (k+1) :=
      iso.trans (completeEquipartiteGraph.turanGraph (r:=a+2) (t:=k+1)).symm
    have canonical := balanced_turan_parameters a k
    exact ⟨fun v => (e.degree_eq v).symm.trans (canonical.degree_eq _),
      fun v => (trianglesAt_iso e v).trans (canonical.triangles_eq _)⟩

#print axioms center_components_exact
#print axioms fixed_order_turan_recognition
#print axioms connected_recognition_iff
end TriangleRegular
