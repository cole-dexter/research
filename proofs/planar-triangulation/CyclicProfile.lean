/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import CyclicList

namespace CyclicLayers

/-- A linear segment of occupied layers starting at the occupancy of its predecessor. -/
private theorem walk_segment (n m : ℕ → ℤ) (q : ℕ)
    (steps : ∀ i, i < q → n i ≤ n (i+1) + m i) :
    Walk (n 0) ((List.range q).map (fun i => (n (i+1),m i))) (n q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.range_succ, List.map_append]
    exact (walk_append_iff ..).mpr
      ⟨n q, ih (fun i hi => steps i (Nat.lt_succ_of_lt hi)), steps q (Nat.lt_succ_self q), rfl⟩

private theorem range_sum (f : ℕ → ℤ) (q : ℕ) :
    ((List.range q).map f).sum = ∑ i ∈ Finset.range q, f i := by
  induction q with
  | zero => simp
  | succ q ih => simp [List.range_succ,Finset.sum_range_succ,ih]

/-- The cyclic occupancy bound in indexed coordinates. Each index is one destination
layer, with the predecessor of layer zero given by the last occupied index q−1. -/
theorem cyclic_profile_bound (q : ℕ) (length : 3 ≤ q) (n m : ℕ → ℤ)
    (cost : ∀ i < q, 0 ≤ m i) (tri : ∀ i < q, 2*n i ≤ m i*(m i-1))
    (first : n (q-1) ≤ n 0+m 0)
    (steps : ∀ i, i+1 < q → n i ≤ n (i+1)+m (i+1)) :
    6*(∑ i ∈ Finset.range q,n i) ≤ (∑ i ∈ Finset.range q,m i)^2 -
        3*(∑ i ∈ Finset.range q,m i) + 6 := by
  let X : ℕ → ℤ := fun i => if i=0 then n (q-1) else n (i-1)
  have xval (i : ℕ) : X (i+1) = n i := by simp [X]
  have closed : X q = X 0 := by simp [X]
  have w := walk_segment X m q (by
    intro i hi
    rw [xval i]
    cases i with
    | zero => simpa [X] using first
    | succ i => rw [xval i]; exact steps i hi)
  rw [closed] at w
  let L : List Layer := (List.range q).map (fun i => (n i,m i))
  have wl : Walk (X 0) L (X 0) := by simpa only [xval, L] using w
  have g (x) (hx : x ∈ L) : 0 ≤ x.2 ∧ 2*x.1 ≤ x.2*(x.2-1) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact ⟨cost i (List.mem_range.mp hi),tri i (List.mem_range.mp hi)⟩
  have bound := cyclic_occupancy_bound L (X 0) (by simpa [L] using length) wl g
  simpa [L,List.map_map, Function.comp_def,range_sum] using bound

#print axioms cyclic_profile_bound

end CyclicLayers
