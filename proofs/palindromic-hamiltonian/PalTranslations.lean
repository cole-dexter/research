import PalindromeCount
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Perm

/-! Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace PalindromeHamiltonian

variable {G : Type*} [Group G] [DecidableEq G]

omit [DecidableEq G] in
theorem vertices_left (a x : G) (w : List G) :
    vertices (a*x) w = (vertices x w).map (fun z => a*z) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih => simp [vertices,mul_assoc,ih]

omit [DecidableEq G] in
theorem vertices_automorphism (f : G ≃* G) (x : G) (w : List G) :
    vertices (f x) (w.map f) = (vertices x w).map f := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih => simp only [List.map_cons,vertices,←map_mul,ih]

theorem valid_left {S : Finset G} {x y : G} {w : List G} (a : G) (h : Valid S x y w) :
    Valid (S.image (a*·)) (a*x) (a*y) w := by
  obtain ⟨pal,last,nd,eq⟩ := h
  refine ⟨pal,by rw [mul_assoc,last], ?_, ?_⟩
  · rw [vertices_left]
    exact nd.map (fun _ _ h => mul_left_cancel h)
  · rw [vertices_left,←eq]
    ext z
    simp

theorem valid_map_aut {S : Finset G} {x y : G} {w : List G} (f : G ≃* G)
    (h : Valid S x y w) : Valid (S.image f) (f x) (f y) (w.map f) := by
  obtain ⟨pal,last,nd,eq⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · rw [←List.map_reverse,pal]
  · rw [←map_list_prod,←map_mul,last]
  · rw [vertices_automorphism]
    exact nd.map f.injective
  · rw [vertices_automorphism,←eq]
    ext z
    simp

theorem valid_map_aut_iff {S : Finset G} {x y : G} {w : List G} (f : G ≃* G) :
    Valid (S.image f) (f x) (f y) (w.map f) ↔ Valid S x y w := by
  constructor
  · intro h
    simpa [Finset.image_image,Function.comp_def] using valid_map_aut f.symm h
  · exact valid_map_aut f

theorem mapped_mem_hamiltonWords [Fintype G] {k : ℕ} {w : List G} (f : G ≃* G)
    (h : w∈hamiltonWords k) : w.map f ∈ hamiltonWords k := by
  rw [mem_hamiltonWords] at h ⊢
  obtain ⟨len,pal,nd,covers⟩ := h
  have vertices_eq : vertices 1 (w.map f) = (vertices 1 w).map f := by
    simpa using vertices_automorphism f 1 w
  rw [List.length_map,←List.map_reverse,pal,vertices_eq]
  refine ⟨len,rfl,nd.map f.injective,?_⟩
  intro y
  exact List.mem_map.mpr ⟨f.symm y,covers _,f.apply_symm_apply y⟩

abbrev FourLetters := Equiv.Perm (Fin 4)

/-- Specialization of the proved recurrence to Kagey's 23-step words. -/
theorem s4_count_by_recurrence :
    (hamiltonWords (G:=FourLetters) 11).card =
      ∑ y : FourLetters, count 11 Finset.univ (1 : FourLetters) y :=
  (total_eq_card 11).symm

theorem s4_membership (w : List FourLetters) :
    w∈hamiltonWords 11 ↔ w.length=23 ∧ w.reverse=w ∧
      (vertices 1 w).Nodup ∧ ∀ x : FourLetters, x ∈ vertices 1 w :=
  mem_hamiltonWords 11 w

end PalindromeHamiltonian
