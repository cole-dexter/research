import PalGroupTable
import NormalizeScalar

/-!
# Grouping palindromic Hamilton counts by terminal conjugacy class

Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.
-/

namespace PalindromeHamiltonian.Certificate
open Finset

def classOf (i : Fin 24) : Fin 5 :=
  (#v[4,0,0,1,1,0,0,2,1,3,3,1,1,3,0,1,2,3,3,1,1,0,3,2] : Vector (Fin 5) 24)[i]

def normalizer (i : Fin 24) : Fin 24 :=
  (#v[0,0,3,0,1,2,16,0,9,0,1,8,11,4,13,6,2,2,5,10,7,12,3,3] : Vector (Fin 24) 24)[i]

def representative (c : Fin 5) : Fin 24 :=
  (#v[1,3,7,9,0] : Vector (Fin 24) 5)[c]

def classSize (c : Fin 5) : Nat := (#v[6,8,3,6,1] : Vector Nat 5)[c]

private abbrev mulIdx (i j : Fin 24) : Fin 24 :=
  ⟨mulCode i.val j.val, mulCode_lt i.isLt j.isLt⟩

private abbrev invIdx (i : Fin 24) : Fin 24 := ⟨invCode i.val, invCode_lt i.isLt⟩

private theorem normalized_codes : ∀ i : Fin 24,
    mulIdx (mulIdx (normalizer i) i) (invIdx (normalizer i)) = representative (classOf i) := by
  decide +kernel

theorem normalize_element (i : Fin 24) :
    MulAut.conj (element (normalizer i)) (element i) = element (representative (classOf i)) := by
  rw [MulAut.conj_apply,← element_inv,← element_mul,← element_mul]
  exact congrArg element (normalized_codes i)

theorem class_card : ∀ c : Fin 5, (univ.filter fun i => classOf i = c).card = classSize c := by
  decide +kernel

/-- A conjugacy-invariant statistic summed over all labelled permutations. -/
theorem sum_classes (f : FourLetters → Nat)
    (h : ∀ a x, f (MulAut.conj a x) = f x) :
    ∑ y : FourLetters, f y = 6*f (element 1) + 8*f (element 3) + 3*f (element 7) +
      6*f (element 9) + f 1 := by
  calc
    _ = ∑ i : Fin 24, f (element i) :=
      (Fintype.sum_equiv element (fun i => f (element i)) f (fun _ => rfl)).symm
    _ = ∑ c : Fin 5, ∑ i ∈ (univ.filter fun i => classOf i = c), f (element i) :=
      (sum_fiberwise univ classOf (fun i => f (element i))).symm
    _ = ∑ c : Fin 5, classSize c * f (element (representative c)) := by
      apply sum_congr rfl
      intro c _
      calc
        _ = ∑ _i ∈ (univ.filter fun i => classOf i = c), f (element (representative c)) := by
          apply sum_congr rfl
          intro i hi
          rw [← (mem_filter.mp hi).2,← normalize_element,h]
        _ = _ := by simp [class_card]
    _ = _ := by
      rw [Fin.sum_univ_five]
      change 6*f (element 1) + 8*f (element 3) + 3*f (element 7) + 6*f (element 9) +
        1*f (element 0) = _
      rw [element_zero,one_mul]

/-- Any odd-length recurrence on the full group has just four nonzero kinds of terminal. -/
theorem count_by_classes (k : ℕ) :
    (∑ y : FourLetters, count k univ 1 y) =
      6*count k univ 1 (element 1) + 8*count k univ 1 (element 3) +
      3*count k univ 1 (element 7) + 6*count k univ 1 (element 9) := by
  have h (a x : FourLetters) : count k univ 1 (MulAut.conj a x) = count k univ 1 x := by
    have he := count_automorphism k (MulAut.conj a) univ 1 x
    simpa only [map_one,image_univ_of_surjective (MulAut.conj a).surjective] using he
  rw [sum_classes (fun x => count k univ 1 x) h, count_invalid k univ (1 : FourLetters) 1
    (by simp),Nat.add_zero]

theorem s4_words_by_classes :
    (hamiltonWords (G:=FourLetters) 11).card =
      6*count 11 univ 1 (element 1) + 8*count 11 univ 1 (element 3) +
      3*count 11 univ 1 (element 7) + 6*count 11 univ 1 (element 9) :=
  s4_count_by_recurrence.trans (count_by_classes 11)

end PalindromeHamiltonian.Certificate
