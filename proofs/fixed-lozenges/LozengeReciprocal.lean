import LozengeCount
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Lozenge

private theorem revLen (s : List ℕ) (d : ℕ) : (reciprocalRev s d).length = d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [reciprocalRev,ih]

private theorem list_range_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,List.sum_append,Finset.sum_range_succ,ih]

private theorem dot {R : Type*} [CommSemiring R] (s v : List ℕ) (n : ℕ)
    (hs : n ≤ s.length) (hv : v.length = n) :
    (((List.zipWith (·*·) s v).sum : ℕ) : R) =
      ∑ i ∈ Finset.range n, (s[i]! : R)*(v[i]! : R) := by
  rw [Nat.cast_list_sum,←list_range_sum]
  congr 1
  apply List.ext_getElem
  · simp [hv,min_eq_right hs]
  · intro i hleft hright
    have hi : i<n := by simpa using hright
    have his : i<s.length := by omega
    have hiv : i<v.length := by omega
    simp [List.getElem_zipWith,List.getElem?_eq_getElem his,List.getElem?_eq_getElem hiv]

private theorem old_digit (l : List ℕ) (a i : ℕ) (hi : i < l.length) :
    (l++[a])[i]! = l[i]! := by
  have h : i < (l++[a]).length := by simp; omega
  rw [getElem!_pos (l++[a]) i h,List.getElem_append_left hi,getElem!_pos l i hi]

private theorem last_digit (l : List ℕ) (a : ℕ) : (l++[a])[l.length]! = a := by
  have h : l.length < (l++[a]).length := by simp
  rw [getElem!_pos (l++[a]) _ h,List.getElem_append_right le_rfl]
  simp

/-- A list of coefficients of S determines the truncated reciprocal of 1−XS. -/
theorem reciprocalRev_spec {R : Type*} [CommSemiring R] (s : List ℕ) (d : ℕ) (f g : ℕ → R)
    (hs : d ≤ s.length) (hc : ∀ i, i < d → (s[i]! : R) = f i) (hg0 : g 0 = 1)
    (hg : ∀ j, j < d → g (j+1) = ∑ i ∈ Finset.range (j+1), f i * g (j-i)) :
    ∀ i, i ≤ d → ((reciprocalRev s d).reverse[i]! : R) = g i := by
  induction d with
  | zero =>
    intro i h
    obtain rfl : i=0 := by omega
    simpa [reciprocalRev] using hg0.symm
  | succ d ih =>
    have prev := ih (by omega) (fun i hi => hc i (by omega)) (fun j hj => hg j (by omega))
    let v := reciprocalRev s d
    have hv : v.length = d+1 := revLen s d
    have hr : v.reverse.length = d+1 := by simpa only [List.length_reverse] using hv
    let z := (List.zipWith (·*·) s v).sum
    intro i hi
    change (((z::v).reverse)[i]! : R) = g i
    rw [List.reverse_cons]
    by_cases old : i ≤ d
    · rw [old_digit v.reverse z i (by omega)]
      exact prev i old
    have eq : i = v.reverse.length := by omega
    rw [eq,last_digit,hr,hg d (by omega)]
    change (((List.zipWith (·*·) s v).sum : ℕ) : R) = _
    rw [dot s v (d+1) hs hv]
    apply Finset.sum_congr rfl
    intro j hj
    have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [hc j (by omega)]
    congr 1
    have h := prev (d-j) (by omega)
    have hvj : j<v.length := by omega
    have hrj : d-j < v.reverse.length := by omega
    change (v.reverse[d-j]! : R) = g (d-j) at h
    rw [getElem!_pos v.reverse (d-j) hrj,List.getElem_reverse] at h
    rw [getElem!_pos v j hvj]
    have eqj : v.length-1-(d-j)=j := by omega
    simpa only [eqj] using h

end Lozenge
