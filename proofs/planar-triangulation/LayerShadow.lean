/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Order.Basic

namespace PlanarTriangle

open Finset
open scoped Pointwise

/-- A finite lattice set with both of its positive coordinate neighbors included
in a superset injects into the unordered pairs of newly occupied sites. -/
theorem layer_shadow_of_steps (D Y : Finset (ℤ × ℤ))
    (contained : D ⊆ Y)
    (right : ∀ p ∈ D, (p.1+1, p.2) ∈ Y)
    (up : ∀ p ∈ D, (p.1, p.2+1) ∈ Y) :
    D.card ≤ (Y.card - D.card).choose 2 := by
  classical
  let frontier := Y \ D
  have rightEnd (p : D) : ∃ q ∈ frontier, q.2 = p.val.2 := by
    let row := D.filter (fun a => a.2 = p.val.2)
    have hp : p.val ∈ row := by simp [row, p.property]
    obtain ⟨a, ha, max_a⟩ := row.exists_max_image Prod.fst ⟨_, hp⟩
    have membership := Finset.mem_filter.mp ha
    refine ⟨(a.1+1, a.2), Finset.mem_sdiff.mpr ⟨right _ membership.1, ?_⟩, membership.2⟩
    intro hs
    have contradiction := max_a (a.1+1, a.2) (Finset.mem_filter.mpr ⟨hs, membership.2⟩)
    dsimp at contradiction
    omega
  have topEnd (p : D) : ∃ q ∈ frontier, q.1 = p.val.1 ∧ p.val.2 < q.2 := by
    let col := D.filter (fun a => a.1 = p.val.1)
    have hp : p.val ∈ col := by simp [col, p.property]
    obtain ⟨a, ha, max_a⟩ := col.exists_max_image Prod.snd ⟨_, hp⟩
    have membership := Finset.mem_filter.mp ha
    refine ⟨(a.1, a.2+1), Finset.mem_sdiff.mpr ⟨up _ membership.1, ?_⟩, membership.2, ?_⟩
    · intro hs
      have contradiction := max_a (a.1, a.2+1) (Finset.mem_filter.mpr ⟨hs, membership.2⟩)
      dsimp at contradiction
      omega
    · have le := max_a p.val hp
      dsimp at le ⊢
      omega
  choose R hR hRy using rightEnd
  choose U hU hUx hUy using topEnd
  have heights (p : D) : (R p).2 < (U p).2 := (hRy p) ▸ hUy p
  have sep (p : D) : R p ≠ U p := by
    intro he
    simpa [he] using heights p
  let encode (p : D) : frontier.powersetCard 2 :=
    ⟨{R p, U p}, Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (hR p) (Finset.singleton_subset_iff.mpr (hU p)), Finset.card_pair (sep p)⟩⟩
  have inj : Function.Injective encode := by
    intro p q h
    have e : ({R p, U p} : Finset _) = {R q, U q} := congrArg Subtype.val h
    have rmem : R p ∈ ({R q, U q} : Finset _) := e ▸ (by simp)
    have umem : U p ∈ ({R q, U q} : Finset _) := e ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at rmem umem
    obtain ⟨re, ue⟩ : R p = R q ∧ U p = U q := by
      rcases rmem with rr | ru <;> rcases umem with ur | uu
      · exact (sep p (rr.trans ur.symm)).elim
      · exact ⟨rr,uu⟩
      · have lt := heights p
        rw [ru, ur] at lt
        exact (not_lt_of_gt (heights q) lt).elim
      · exact (sep p (ru.trans uu.symm)).elim
    apply Subtype.ext
    exact Prod.ext ((hUx p).symm.trans ((congrArg Prod.fst ue).trans (hUx q)))
      ((hRy p).symm.trans ((congrArg Prod.snd re).trans (hRy q)))
  have hc := Fintype.card_le_of_injective encode inj
  simpa [frontier, Finset.card_powersetCard, Finset.card_sdiff_of_subset contained] using hc

theorem triangle_layer_shadow (D : Finset (ℤ × ℤ)) :
    D.card ≤ ((D + ({(0,0), (1,0), (0,1)} : Finset (ℤ × ℤ))).card - D.card).choose 2 := by
  apply layer_shadow_of_steps
  · intro p hp
    have hm := Finset.add_mem_add hp (show (0,0) ∈ ({(0,0), (1,0), (0,1)} : Finset (ℤ × ℤ)) by simp)
    simpa [Prod.add_def] using hm
  · intro p hp
    have hm := Finset.add_mem_add hp (show (1,0) ∈ ({(0,0), (1,0), (0,1)} : Finset (ℤ × ℤ)) by simp)
    simpa [Prod.add_def] using hm
  · intro p hp
    have hm := Finset.add_mem_add hp (show (0,1) ∈ ({(0,0), (1,0), (0,1)} : Finset (ℤ × ℤ)) by simp)
    simpa [Prod.add_def] using hm

#print axioms triangle_layer_shadow
end PlanarTriangle
