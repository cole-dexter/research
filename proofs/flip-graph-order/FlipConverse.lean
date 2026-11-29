import FlipSlack

/-! Triangle-free systems of red perfect matchings on equal blue cliques.
Co-authors and owners are Cole Dexter and GPT 6.2 Astra. -/
namespace FlipGraph

open Endpoint

/-- Any collection of r+1 blue cliques of size b+1, with one perfect red
matching between every pair and no all-red triangle, realizes the flip
parameters whenever the blue clique contains more than r edges. -/
theorem matching_system_isFlip {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
    (g : Coloring V) (f : V → I) (b r : Nat) (fit : 2*(r+1) ≤ b*(b+1))
    (num : Fintype.card I=r+1)
    (sizes : ∀ i : I, (Finset.univ.filter (fun x : V => f x=i)).card=b+1)
    (blue : ∀ x y, g.blue x y ↔ f x=f y ∧ x≠y)
    (across : ∀ {x y}, g.red x y → f x≠f y)
    (matching : ∀ x i, i≠f x → ∃! y, f y=i ∧ g.red x y)
    (triangle : ∀ {x y z}, g.red x y → g.red x z → ¬g.red y z) :
    IsFlip g b r ∧ Fintype.card V=(b+1)*(r+1) := by
  classical
  have unique {x u v : V} (ru : g.red x u) (rv : g.red x v) (e : f u=f v) : u=v :=
    (matching x (f u) (across ru).symm).unique ⟨rfl,ru⟩ ⟨e.symm,rv⟩
  have noR {x u v : V} (ru : g.red x u) (rv : g.red x v) : ¬g.adj u v := by
    rintro (buv | ruv)
    · obtain ⟨e,ne⟩ := (blue u v).mp buv
      exact ne (unique ru rv e)
    · exact triangle ru rv ruv
  have tri {x u v : V} (xu : g.adj x u) (xv : g.adj x v) (uv : g.adj u v) : g.blue x u := by
    rcases xu with good | red
    · exact good
    rcases xv with xv | xv
    · rcases uv with uv | uv
      · exact False.elim (across red (((blue x v).mp xv).1.trans ((blue u v).mp uv).1.symm))
      · exact False.elim (noR (g.red_symm red) uv (Or.inl xv))
    · exact False.elim (noR red xv uv)
  have bd (x : V) : (neighbors g.blue x).card=b := by
    let S := Finset.univ.filter (fun y : V => f y=f x)
    have e : neighbors g.blue x = S.erase x := by
      ext y
      simp [S,blue,eq_comm,and_comm]
    rw [e,Finset.card_erase_of_mem (by simp [S]),show S.card=b+1 from sizes _]
    omega
  have rd (x : V) : (neighbors g.red x).card=r := by
    have e : (neighbors g.red x).image f = Finset.univ.erase (f x) := by
      ext i
      simp only [Finset.mem_image,mem_neighbors,Finset.mem_erase,Finset.mem_univ,and_true]
      constructor
      · rintro ⟨y,ry,rfl⟩
        exact (across ry).symm
      · intro ne
        obtain ⟨y,⟨e,ry⟩,_⟩ := matching x i ne
        exact ⟨y,ry,e⟩
    rw [← Finset.card_image_of_injOn (f:=f) (by
      intro u hu v hv eq; exact unique (mem_neighbors.mp hu) (mem_neighbors.mp hv) eq),e,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,num]
    omega
  have noSlack (x u v : V) : slack g x u v = 0 := by
    by_cases eq : u=v
    · subst v; simp [slack,flag,g.blue_irrefl,g.red_irrefl]
    by_cases pair : g.blue x u ∧ g.blue x v
    · have buv := (blue u v).mpr ⟨((blue x u).mp pair.1).1.symm.trans ((blue x v).mp pair.2).1,eq⟩
      simp [slack,flag,eq,pair.1,pair.2,buv,g.disjoint buv,show g.adj x u from Or.inl pair.1,
        show g.adj x v from Or.inl pair.2]
    · have nb : flag (g.blue x u)*flag (g.blue x v)=0 := by
        by_cases yes : g.blue x u
        · simp [flag,show ¬g.blue x v from fun h => pair ⟨yes,h⟩]
        · simp [flag,yes]
      rw [slack,if_neg eq,nb]
      by_cases ax : g.adj x u
      · by_cases ay : g.adj x v
        · have forbidden : ¬g.adj u v := by
            intro edge
            have rev : g.adj v u := edge.elim (fun h => Or.inl (g.blue_symm h))
              (fun h => Or.inr (g.red_symm h))
            exact pair ⟨tri ax ay edge,tri ay ax rev⟩
          simp [flag,show ¬g.blue u v from fun h => forbidden (Or.inl h),
            show ¬g.red u v from fun h => forbidden (Or.inr h)]
        · simp [flag,ay]
      · simp [flag,ax]
  refine ⟨⟨bd,rd,?_⟩,?_⟩
  · intro x
    have bal := center_balance g x (bd x) (rd x)
    simp only [noSlack,Finset.sum_const_zero,add_zero] at bal
    have bound : (2:ℤ)*(r+1) ≤ b*(b+1) := by exact_mod_cast fit
    omega
  · have fsum := Finset.card_eq_sum_card_fiberwise (f:=f) (s:=Finset.univ) (t:=Finset.univ)
      (fun x _ => Finset.mem_univ (f x))
    simpa [sizes,num,Nat.mul_comm] using fsum

end FlipGraph
