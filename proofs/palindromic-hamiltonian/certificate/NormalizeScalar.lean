/- Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
import PalTranslations

namespace PalindromeHamiltonian

variable {G : Type*} [Group G] [DecidableEq G] [Fintype G]

theorem count_left (k : ℕ) (a : G) (S : Finset G) (x y : G) :
    count k (S.image (a*·)) (a*x) (a*y) = count k S x y := by
  rw [count_eq_card,count_eq_card]
  congr 1
  ext w
  simp only [mem_words]
  refine and_congr_right fun _ => ⟨fun h => ?_,valid_left a⟩
  simpa [Finset.image_image,Function.comp_def] using valid_left a⁻¹ h

theorem count_automorphism (k : ℕ) (f : G ≃* G) (S : Finset G) (x y : G) :
    count k (S.image f) (f x) (f y) = count k S x y := by
  rw [count_eq_card,count_eq_card]
  have eq : (words k S x y).image (List.map f) = words k (S.image f) (f x) (f y) := by
    ext w
    simp only [Finset.mem_image,mem_words]
    constructor
    · rintro ⟨v,⟨length,h⟩,rfl⟩
      exact ⟨by simpa using length,valid_map_aut f h⟩
    · rintro ⟨len,h⟩
      have heq : (w.map f.symm).map f=w := by simp [Function.comp_def]
      exact ⟨w.map f.symm,⟨by simpa using len,(valid_map_aut_iff f).mp (heq.symm ▸ h)⟩,heq⟩
  rw [←eq,Finset.card_image_of_injective _ (List.map_injective_iff.mpr f.injective)]

theorem count_reverse (k : ℕ) (S : Finset G) (x y : G) :
    count k S y x = count k S x y := by
  induction k generalizing S x y with
  | zero =>
    rw [count,count]
    by_cases h : x=y
    · simp [h]
    · simp [h,Ne.symm h,Finset.pair_comm]
  | succ k ih =>
    rw [count,count]
    by_cases h : x∈S ∧ y∈S ∧ x≠y
    · have h' : y∈S ∧ x∈S ∧ y≠x := ⟨h.2.1,h.1,Ne.symm h.2.2⟩
      rw [if_pos h,if_pos h']
      have eqs : (S.erase y).erase x = (S.erase x).erase y := by ext i; simp; tauto
      rw [eqs]
      conv_lhs => enter [2,g]; rw [ih]
      exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => by simp)
    · have h' : ¬(y∈S ∧ x∈S ∧ y≠x) := fun q => h ⟨q.2.1,q.1,Ne.symm q.2.2⟩
      rw [if_neg h,if_neg h']

/-- Two-sided affine relabelings combine left translation and conjugation. -/
theorem count_affine (k : ℕ) (a b : G) (S : Finset G) (x y : G) :
    count k (S.image (fun z => a*z*b)) (a*x*b) (a*y*b) = count k S x y := by
  have lhs := count_left k (a*b) (S.image (MulAut.conj b⁻¹)) ((MulAut.conj b⁻¹) x)
    ((MulAut.conj b⁻¹) y)
  have eq := lhs.trans (count_automorphism k (MulAut.conj b⁻¹) S x y)
  simpa [Finset.image_image,Function.comp_def,MulAut.conj_apply,mul_assoc] using eq

theorem count_invalid (k : ℕ) (S : Finset G) (x y : G) (h : ¬(x∈S ∧ y∈S ∧ x≠y)) :
    count k S x y = 0 := by
  cases k with
  | zero =>
    rw [count,if_neg]
    rintro ⟨ne,rfl⟩
    exact h ⟨by simp,by simp,ne⟩
  | succ k => simp [count,h]

def eligible (I : Finset G) (p : G) : Finset G :=
  Finset.univ.filter fun g => g∈I ∧ p*g⁻¹∈I ∧ g≠p*g⁻¹

theorem count_from_one (k : ℕ) (S : Finset G) (p : G)
    (h : 1∈S ∧ p∈S ∧ 1≠p) :
    count (k+1) S 1 p = ∑ g ∈ eligible ((S.erase 1).erase p) p,
      count k ((S.erase 1).erase p) g (p*g⁻¹) := by
  rw [count,if_pos h]
  simp only [one_mul,eligible,Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  split
  · rfl
  · exact count_invalid _ _ _ _ (by assumption)

end PalindromeHamiltonian
