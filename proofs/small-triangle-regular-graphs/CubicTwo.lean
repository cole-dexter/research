import SmallOrder

/-! A nonempty cubic graph cannot contain exactly two triangles at every vertex.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.Small
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem no_cubic_two (inh : Nonempty V) (reg : IsTriangleRegular G 3 2) : False := by
  classical
  let T := G.cliqueFinset 3
  let atV (v : V) := T.filter (fun w => v∈w)
  have two (v : V) : (atV v).card=2 := (trianglesAt_eq_cliques G v).symm.trans (reg.triangles_eq v)
  have other {v : V} {t : Finset V} (ht : t∈T) (hv : v∈t) :
      ∃ u∈T, v∈u ∧ u≠t := by
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (two v)
    have here : t∈atV v := mem_filter.mpr ⟨ht,hv⟩
    have hx : x∈atV v := by rw [eq]; simp
    have hy : y∈atV v := by rw [eq]; simp
    rcases mem_insert.mp (eq ▸ here) with same|same
    · subst t; exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2,ne.symm⟩
    · have same' := mem_singleton.mp same
      subst t; exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,ne⟩
  have uniq {v : V} {t u w : Finset V} (ht : t∈atV v) (hu : u∈atV v) (hw : w∈atV v)
      (ut : u≠t) (wt : w≠t) : u=w := by
    obtain ⟨x,y,_,eq⟩ := card_eq_two.mp (two v)
    rw [eq] at ht hu hw
    simp only [mem_insert,mem_singleton] at ht hu hw
    grind
  have meet {v : V} {t u : Finset V} (ht : t∈T) (hu : u∈T) (vt : v∈t) (vu : v∈u) :
      ∃ w, w≠v ∧ w∈t ∧ w∈u := by
    have edge {s : Finset V} (hs : s∈T) (vs : v∈s) : s.erase v ⊆ G.neighborFinset v := by
      intro x hx
      exact (G.mem_neighborFinset v x).mpr ((G.mem_cliqueFinset_iff.mp hs).1 vs
        (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm)
    have ct := (G.mem_cliqueFinset_iff.mp ht).2
    have cu := (G.mem_cliqueFinset_iff.mp hu).2
    have bnd := card_le_card (union_subset (edge ht vt) (edge hu vu))
    rw [G.card_neighborFinset_eq_degree,reg.degree_eq] at bnd
    have sizes := card_union_add_card_inter (t.erase v) (u.erase v)
    rw [card_erase_of_mem vt, card_erase_of_mem vu,ct,cu] at sizes
    obtain ⟨w,hm⟩ := card_pos.mp (by omega : 0<((t.erase v)∩(u.erase v)).card)
    obtain ⟨wt,wu⟩ := mem_inter.mp hm
    exact ⟨w,(mem_erase.mp wt).1,(mem_erase.mp wt).2,(mem_erase.mp wu).2⟩
  obtain ⟨a⟩ := inh
  obtain ⟨t,ta⟩ := card_pos.mp (by rw [two]; decide : 0<(atV a).card)
  obtain ⟨ht,at_⟩ := mem_filter.mp ta
  obtain ⟨u,hu,au,ut⟩ := other ht at_
  obtain ⟨b,ba,bt,bu⟩ := meet ht hu at_ au
  have ct := (G.mem_cliqueFinset_iff.mp ht).2
  have cu := (G.mem_cliqueFinset_iff.mp hu).2
  have bad : ¬t⊆u := fun sub => ut (eq_of_subset_of_card_le sub (by omega)).symm
  obtain ⟨c,ct_,cu_⟩ := not_subset.mp bad
  have ca : c≠a := fun eq => cu_ (eq ▸ au)
  have cb : c≠b := fun eq => cu_ (eq ▸ bu)
  have triple : ({a,b,c} : Finset V)=t := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · simp [ct,ba.symm,ca.symm,cb.symm]
  obtain ⟨w,hw,cw,wt⟩ := other ht ct_
  obtain ⟨d,dc,dt,dw⟩ := meet ht hw ct_ cw
  rw [←triple] at dt
  simp only [mem_insert,mem_singleton] at dt
  have du : d∈u := by rcases dt with rfl|rfl|he; exact au; exact bu; exact (dc he).elim
  have dt' : d∈t := by rw [←triple]; simpa only [mem_insert,mem_singleton] using dt
  have same := uniq (v:=d) (mem_filter.mpr ⟨ht,dt'⟩) (mem_filter.mpr ⟨hu,du⟩) (mem_filter.mpr ⟨hw,dw⟩) ut wt
  exact cu_ (same ▸ cw)

#print axioms no_cubic_two
end TriangleRegular.Small
