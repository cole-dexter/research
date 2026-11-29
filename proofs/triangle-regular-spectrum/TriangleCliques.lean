import TriangleGraph
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace TriangleRegular
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of edges in the open neighborhood is literally the number of
three-vertex cliques of G containing the specified vertex. -/
theorem trianglesAt_eq_cliques (v : V) :
    trianglesAt G v = ((G.cliqueFinset 3).filter fun t => v ∈ t).card := by
  classical
  let s := G.neighborFinset v
  let I := G.induce (s : Set V)
  let emb := Function.Embedding.subtype (· ∈ (s : Set V))
  let lift := fun e : Sym2 (s : Set V) => insert v (e.toFinset.map emb)
  change I.edgeFinset.card = _
  have omitV (e : Sym2 (s : Set V)) : v ∉ e.toFinset.map emb := by
    intro h
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp h
    have eq : x.val = v := hx
    have hxv : x.val ∈ G.neighborFinset v := x.prop
    rw [eq] at hxv
    exact G.notMem_neighborFinset_self v hxv
  refine Finset.card_bij (fun e _ => lift e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x.val y.val := (SimpleGraph.mem_edgeFinset.mp he : I.Adj x y)
      have hxv : G.Adj v x.val := (G.mem_neighborFinset _ _).mp x.prop
      have hyv : G.Adj v y.val := (G.mem_neighborFinset _ _).mp y.prop
      have eq : lift s(x,y) = {v,x.val,y.val} := by simp [lift,Sym2.toFinset_mk_eq,emb]
      rw [eq,Finset.mem_filter]
      refine ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_,?_,⟩,by simp⟩
      · rw [Finset.coe_insert,Finset.coe_insert,Finset.coe_singleton,G.isClique_insert,G.isClique_pair]
        refine ⟨fun _ => hxy,?_⟩
        intro b hb _
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
        exact hb.elim (fun h => h ▸ hxv) (fun h => h ▸ hyv)
      · simp [hxv.ne,hyv.ne,hxy.ne]
  · intro e he f hf eq
    have erased := congrArg (fun t : Finset V => t.erase v) eq
    have mapped : e.toFinset.map emb = f.toFinset.map emb := by
      simpa [lift,Finset.erase_insert (omitV e),Finset.erase_insert (omitV f)] using erased
    have same := Finset.map_injective emb mapped
    exact Sym2.ext fun x => by rw [←Sym2.mem_toFinset,←Sym2.mem_toFinset,same]
  · intro t ht
    obtain ⟨hcl,hv⟩ := Finset.mem_filter.mp ht
    have htri := SimpleGraph.mem_cliqueFinset_iff.mp hcl
    have hc : (t.erase v).card=2 := by rw [Finset.card_erase_of_mem hv,htri.2]
    obtain ⟨x,y,hxy,hpair⟩ := Finset.card_eq_two.mp hc
    have hx : x∈t.erase v := hpair ▸ (by simp)
    have hy : y∈t.erase v := hpair ▸ (by simp)
    obtain ⟨hxv,hxt⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyv,hyt⟩ := Finset.mem_erase.mp hy
    let x' : (s : Set V) := ⟨x,(G.mem_neighborFinset v x).mpr (htri.1 hv hxt hxv.symm)⟩
    let y' : (s : Set V) := ⟨y,(G.mem_neighborFinset v y).mpr (htri.1 hv hyt hyv.symm)⟩
    refine ⟨s(x',y'),SimpleGraph.mem_edgeFinset.mpr (show I.Adj x' y' from htri.1 hxt hyt hxy),?_⟩
    rw [show lift s(x',y') = insert v {x,y} by simp [lift,emb,Sym2.toFinset_mk_eq,x',y'],←hpair,Finset.insert_erase hv]

end TriangleRegular
