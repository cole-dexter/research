import SpectrumCenters
import EquipartiteRecognition

/-! At a spectral center the clusters are components with a complete equipartite structure.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The nonneighbors of a vertex, including itself, form one part of size `k+1`. -/
theorem equipartite_block (H : Finset V) (k : ℕ)
    (holes : ∀ u∈H, (H \ closedRow G u).card=k ∧
      ∀ x∈H \ closedRow G u, ∀ y∈H \ closedRow G u, x≠y → y∉closedRow G x) :
    ∃ m : ℕ, H.card=m*(k+1) ∧ Nonempty (G.induce (H : Set V) ≃g completeEquipartiteGraph m (k+1)) := by
  classical
  let B := G.induce (H : Set V)
  have complete : B.IsCompleteMultipartite := by
    refine ⟨?_⟩
    intro x u y hxu huy hxy
    change ¬G.Adj x.val u.val at hxu
    change ¬G.Adj u.val y.val at huy
    change G.Adj x.val y.val at hxy
    have hx : x.val≠u.val := fun he => huy (he ▸ hxy)
    have hy : y.val≠u.val := fun he => hxu (he ▸ hxy)
    have xm : x.val∈H \ closedRow G u := mem_sdiff.mpr ⟨x.property, fun z =>
      ((mem_closedRow G).mp z).elim hx (fun h => hxu h.symm)⟩
    have ym : y.val∈H \ closedRow G u := mem_sdiff.mpr ⟨y.property, fun z =>
      ((mem_closedRow G).mp z).elim hy huy⟩
    exact (holes u u.property).2 x xm y ym hxy.ne ((mem_closedRow G).mpr (Or.inr hxy))
  have classes (u : H) : (univ.filter (fun y : H => ¬ B.Adj u y)).card=k+1 := by
    have count : (univ.filter (fun y : H => ¬ B.Adj u y)).card =
        (H.filter (fun y => ¬G.Adj u.val y)).card := by
      apply card_bij (fun y _ => y.val)
      · exact fun y hy => mem_filter.mpr ⟨y.property,(mem_filter.mp hy).2⟩
      · exact fun _ _ _ _ h => Subtype.ext h
      · intro v hv
        exact ⟨⟨v,(mem_filter.mp hv).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,rfl⟩
    have eq : H.filter (fun y => ¬G.Adj u.val y) = insert u.val (H \ closedRow G u) := by
      ext y
      by_cases he : y=u.val
      · subst y; simp [u.property]
      · simp [he,mem_closedRow]
    rw [count,eq,card_insert_of_notMem (by simp), (holes u u.property).1]
  obtain ⟨m,card,iso⟩ := equipartite_of_nonadjacency B (k+1) complete classes
  exact ⟨m,by simpa using card,iso⟩

/-- A form of the local equality data consumed by the graph recognition theorem. -/
def CenterRowShape (s k : ℕ) : Prop := ∀ u : V,
  let H := cluster (closedRow G) s u
  closedRow G u ⊆ H ∧ (H \ closedRow G u).card=k ∧
    ∀ x∈H \ closedRow G u, ∀ y∈H \ closedRow G u, x≠y → y∉closedRow G x

theorem equipartite_cluster (s k : ℕ) (eq : Equivalence (Close (closedRow G) s))
    (shape : CenterRowShape G s k) (u : V) :
    let H := cluster (closedRow G) s u
    ∃ m : ℕ, H.card=m*(k+1) ∧ Nonempty (G.induce (H : Set V) ≃g completeEquipartiteGraph m (k+1)) := by
  apply equipartite_block
  intro v hv
  have same := cluster_eq_of_mem eq hv
  simpa only [same] using (shape v).2

/-- An edge cannot leave a cluster. Connectivity therefore gives a single cluster. -/
theorem cluster_univ_of_connected (s k : ℕ) (eq : Equivalence (Close (closedRow G) s))
    (shape : CenterRowShape G s k) (connected : G.Connected) (u : V) :
    cluster (closedRow G) s u = univ := by
  apply eq_univ_of_forall
  intro v
  apply mem_cluster.mpr
  have path := (G.reachable_iff_reflTransGen u v).mp (connected u v)
  induction path with
  | refl => exact eq.refl u
  | tail _ e ih => exact eq.trans ih (mem_cluster.mp ((shape _).1 ((mem_closedRow G).mpr (Or.inr e))))

theorem connected_equipartite (s k : ℕ) (eq : Equivalence (Close (closedRow G) s))
    (shape : CenterRowShape G s k) (connected : G.Connected) :
    ∃ m : ℕ, Fintype.card V=m*(k+1) ∧ Nonempty (G ≃g completeEquipartiteGraph m (k+1)) := by
  obtain ⟨u⟩ := connected.nonempty
  have h := equipartite_cluster G s k eq shape u
  dsimp only at h
  rw [cluster_univ_of_connected G s k eq shape connected u,card_univ,coe_univ] at h
  obtain ⟨m,card,⟨iso⟩⟩ := h
  exact ⟨m,card,⟨(induceUnivIso G).symm.trans iso⟩⟩

/-- The spectral clusters coincide exactly with the connected components. -/
theorem reachable_iff_cluster (s k : ℕ) (eq : Equivalence (Close (closedRow G) s))
    (shape : CenterRowShape G s k) (u v : V) : G.Reachable u v ↔ v∈cluster (closedRow G) s u := by
  constructor
  · intro path
    apply mem_cluster.mpr
    have walk := (G.reachable_iff_reflTransGen u v).mp path
    clear path
    induction walk with
    | refl => exact eq.refl u
    | tail _ e ih => exact eq.trans ih (mem_cluster.mp ((shape _).1 ((mem_closedRow G).mpr (Or.inr e))))
  · intro hv
    have big := mem_cluster.mp hv
    change s < 2*((closedRow G u) ∩ (closedRow G v)).card at big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<((closedRow G u)∩(closedRow G v)).card by omega)
    have step {a b : V} (h : b∈closedRow G a) : G.Reachable a b := by
      rcases (mem_closedRow G).mp h with he|adj
      · subst b; exact .refl _
      · exact adj.reachable
    exact (step (mem_inter.mp hx).1).trans (step (mem_inter.mp hx).2).symm

/-- For any vertex the graph induced on its actual component is balanced complete multipartite. -/
theorem center_component_recognition {r c k : ℕ} (regular : IsTriangleRegular G r c)
    (center : 2*(r.choose 2-c)=r*k) (large : 128*(k+1)^2<r) (u : V) :
    ∃ m : ℕ, Nonempty (G.induce {v | G.Reachable u v} ≃g completeEquipartiteGraph m (k+1)) := by
  obtain ⟨eq,shape⟩ := center_row_structure G regular center large
  have H := equipartite_cluster G (r+1) k eq shape u
  dsimp only at H
  obtain ⟨m,_,iso⟩ := H
  have ident : ({v | G.Reachable u v} : Set V) = (cluster (closedRow G) (r+1) u : Set V) := by
    ext v
    exact reachable_iff_cluster G (r+1) k eq shape u v
  rw [ident]; exact ⟨m,iso⟩

/-- Connected triangle-regular graphs at the center are balanced Turán graphs. -/
theorem center_connected_turan {r c k : ℕ} (regular : IsTriangleRegular G r c)
    (center : 2*(r.choose 2-c)=r*k) (large : 128*(k+1)^2<r) (connected : G.Connected) :
    ∃ m : ℕ, Fintype.card V=m*(k+1) ∧ Nonempty (G ≃g turanGraph (m*(k+1)) m) := by
  obtain ⟨eq,shape⟩ := center_row_structure G regular center large
  obtain ⟨m,count,⟨iso⟩⟩ := connected_equipartite G (r+1) k eq shape connected
  exact ⟨m,count,⟨iso.trans (completeEquipartiteGraph.turanGraph (r:=m) (t:=k+1))⟩⟩

#print axioms center_connected_turan
#print axioms center_component_recognition
end TriangleRegular
