import NearCliqueRows

/-! Orders of the components at the first positive triangle deficit.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- At the first positive doubled deficit k, the components of a degree-k graph
for k≥3 have exactly k+2 vertices. -/
theorem first_positive_component_divides {rows : V→Finset V} {k : ℕ}
    (hk : 3≤k) (size : ∀ x,(rows x).card=k+1) (self : ∀ x,x∈rows x)
    (sym : ∀ x y,y∈rows x ↔ x∈rows y) (budget : ∀ x,missing rows (rows x)=k) :
    Even k ∧ k+2 ∣ Fintype.card V := by
  have data := (first_gap_rows size self sym budget (by omega) le_rfl).2
  have diff (u v : V) (h : v∈rows u) : (rows u\rows v).card≤1 := by
    by_cases eq:v=u
    · subst v; simp
    · exact (data u v h eq).le
  let B (u : V) := (rows u).biUnion rows
  have shape (u : V) : ∃ z∉rows u, B u=insert z (rows u) := by
    have erase : 0<((rows u).erase u).card := by rw [card_erase_of_mem (self u),size]; omega
    obtain ⟨v,hv⟩ := card_pos.mp erase
    obtain ⟨vu,uv⟩ := mem_erase.mp hv
    have sing := data v u ((sym u v).mp uv) vu.symm
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<(rows v\rows u).card by omega)
    obtain ⟨vz,zu⟩ := mem_sdiff.mp hz
    refine ⟨z,zu,?_⟩
    ext w
    constructor
    · intro hw
      obtain ⟨x,ux,xw⟩ := mem_biUnion.mp hw
      by_cases uw : w∈rows u
      · exact mem_insert_of_mem uw
      · apply mem_insert.mpr <| Or.inl ?_
        have tri := diff_triangle' (rows u) (rows x) (rows w)
        have d2 : (rows u\rows w).card≤2 := by have := diff u x ux; have := diff x w xw; omega
        have parts := card_sdiff_add_card_inter (rows u) (rows w)
        rw [size] at parts
        have d1 := small_diff size sym budget le_rfl (u:=u) (v:=w) (by omega)
        have no : u∉rows w := fun h => uw ((sym w u).mp h)
        have left := mem_sdiff.mpr ⟨self u,no⟩
        have vw : v∈rows w := by
          by_contra nh
          exact vu ((card_le_one.mp d1) v (mem_sdiff.mpr ⟨uv,nh⟩) u left)
        exact (card_le_one.mp sing.le) w (mem_sdiff.mpr ⟨(sym w v).mp vw,uw⟩) z hz
    · intro hw
      rcases mem_insert.mp hw with rfl|mem
      · exact mem_biUnion.mpr ⟨v,uv,vz⟩
      · exact mem_biUnion.mpr ⟨u,self u,mem⟩
  have bc (u : V) : (B u).card=k+2 := by
    obtain ⟨z,nz,eq⟩ := shape u
    rw [eq,card_insert_of_notMem nz,size]
  have own (u : V) : u∈B u := mem_biUnion.mpr ⟨u,self u,self u⟩
  have rowsub (u v : V) (h : v∈B u) : rows v⊆B u := by
    obtain ⟨z,nz,eq⟩ := shape u
    rcases (mem_insert.mp (eq ▸ h)) with zv|mem
    · subst v
      intro w hw
      rw [eq]
      by_cases ex : w=z
      · exact mem_insert.mpr (Or.inl ex)
      apply mem_insert_of_mem
      obtain ⟨x,ux,xz⟩ := mem_biUnion.mp (show z∈B u by rw [eq]; exact mem_insert_self _ _)
      have tri := diff_triangle' (rows z) (rows x) (rows u)
      have d2 : (rows z\rows u).card≤2 := by
        have := diff z x ((sym x z).mp xz)
        have := diff x u ((sym u x).mp ux)
        omega
      have parts := card_sdiff_add_card_inter (rows z) (rows u)
      rw [size] at parts
      have d1 := small_diff size sym budget le_rfl (u:=z) (v:=u) (by omega)
      by_contra nh
      exact ex (card_le_one.mp d1 w (mem_sdiff.mpr ⟨hw,nh⟩) z (mem_sdiff.mpr ⟨self z,nz⟩))
    · exact fun w hw => mem_biUnion.mpr ⟨v,mem,hw⟩
  have same (u v : V) (hv : v∈B u) : B v=B u := by
    apply eq_of_subset_of_card_le _ (by rw [bc,bc])
    intro w hw
    obtain ⟨x,vx,xw⟩ := mem_biUnion.mp hw
    exact rowsub u x (rowsub u v hv vx) xw
  have fibers (U : Finset V) (mem : U∈univ.image B) :
      (univ.filter fun x => B x=U)=U := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp mem
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => h ▸ own x,fun h => same u x h⟩
  have card := card_eq_sum_card_image B (univ : Finset V)
  rw [card_univ] at card
  have sums : (∑ U∈univ.image B,(univ.filter fun x => B x=U).card) =
      ∑ _U∈univ.image B,(k+2) := by
    apply sum_congr rfl
    intro U hU
    rw [fibers U hU]
    obtain ⟨u,_,rfl⟩ := mem_image.mp hU
    exact bc u
  rw [sums,sum_const,nsmul_eq_mul] at card
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  refine ⟨budget u ▸ even_missing rows self sym (rows u),?_⟩
  refine ⟨(univ.image B).card,?_⟩
  rw [card,mul_comm (k+2)]
  rfl

end TriangleRegular
