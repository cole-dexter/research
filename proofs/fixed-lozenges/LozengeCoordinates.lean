import LozengeCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Lozenge

private theorem rev_length (s : List ℕ) (k : ℕ) : (reciprocalRev s k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [reciprocalRev,ih]

theorem ratio_length (n v : ℕ) (deleted : List ℕ) (k : ℕ) : (ratio n v deleted k).length = k+1 := by
  cases k with
  | zero => rfl
  | succ k => simp only [ratio,List.length_reverse,rev_length]

theorem sum_fold_at {A : Type*} (l : List A) (f : A → List ℕ) (k j : ℕ)
    (hj : j < k) (hf : ∀ a : A, (f a).length=k)
    (acc : List ℕ) (ha : acc.length=k) :
    (l.foldl (fun c a => List.zipWith (·+·) c (f a)) acc)[j]! =
    acc[j]! + (l.map fun a => (f a)[j]!).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    let z := List.zipWith (·+·) acc (f a)
    have hz : z.length=k := by simp [z,ha,hf a]
    have hacc : j<acc.length := by omega
    have hfa : j<(f a).length := by rw [hf]; exact hj
    have hzj : j<z.length := by omega
    have he : z[j]! = acc[j]!+(f a)[j]! := by
      rw [getElem!_pos z j hzj,getElem!_pos acc j hacc,getElem!_pos (f a) j hfa]
      exact List.getElem_zipWith
    change (l.foldl _ z)[j]! = acc[j]!+(_ :: _).sum
    rw [ih z hz,he,List.sum_cons,Nat.add_assoc]

private theorem range_sum (d : ℕ) (f : ℕ → ℕ) :
    ((List.range d).map f).sum = ∑ i ∈ Finset.range d, f i := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.range_succ,List.sum_append,Finset.sum_range_succ,ih]

private theorem flat_sum {A : Type*} (l : List A) (f : A → List ℕ) (g : ℕ → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.map_append,List.sum_append,ih]

theorem powerSums_coordinate (d k j : ℕ) (hj : j ≤ k) :
    (powerSums (d+2) k)[j]! =
      ∑ x ∈ Finset.range (d+1), ∑ y ∈ Finset.range (d+1-x),
        (ratio (d+2) (2*((d+2)*x+y)+1) [] k)[j]! := by
  rw [powerSums,sum_fold_at _ _ (k+1) j (by omega) (fun a => ratio_length _ a _ k) _ (by simp)]
  have hz : (List.replicate (k+1) (0:ℕ))[j]! = 0 := by
    rw [getElem!_pos _ _ (by simp; omega)]; simp
  rw [hz,zero_add,down,flat_sum]
  simp only [show d+2-1=d+1 by omega,List.map_map,Function.comp_def,range_sum]

end Lozenge
