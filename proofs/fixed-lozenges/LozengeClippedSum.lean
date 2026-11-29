import LozengeClippedTable
import LozengeLocal
import LozengeThreshold
import LozengeCoordinates
import LozengeNewton
import Mathlib.Data.Nat.Choose.Cast

/-! Sums of the finite threshold table of deletion-ratio coefficients on triangular boards.
Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

namespace Lozenge
namespace Clipped

private theorem root_entry (a b c : ℕ) (h : Fin 7) :
    (ratio (a+b+c+2) (2*((a+b+c+2)*a+b)+1) [] 6)[h.val]! =
      evaluate terms a b c h.val := by
  rw [ratio_clips]
  let i : Fin 4 := ⟨min a 3, by omega⟩
  let j : Fin 4 := ⟨min b 3, by omega⟩
  let k : Fin 4 := ⟨min c 3, by omega⟩
  rw [clipped_table i j k]
  fin_cases h <;> simp [i,j,k,evaluate_clip]

/-- A threshold at barycentric offset (a,b,c) contributes a translated triangular number. -/
private def integrated (ts : List Term) (m h : ℕ) : ℕ :=
  (ts.map fun t => (m+2-(t.a+t.b+t.c)).choose 2 * t.coefficients[h]!).sum

private theorem sum_table (ts : List Term) (m h : ℕ)
    (threshold : ∀ i j k : ℕ,
      (∑ a ∈ Finset.range (m+1), ∑ b ∈ Finset.range (m+1-a),
        if i≤a ∧ j≤b ∧ k≤m-a-b then (1:ℕ) else 0) = (m+2-(i+j+k)).choose 2) :
    (∑ a ∈ Finset.range (m+1), ∑ b ∈ Finset.range (m+1-a),
      evaluate ts a b (m-a-b) h) = integrated ts m h := by
  induction ts with
  | nil => simp [evaluate, integrated]
  | cons t ts ih =>
    have eval_cons (a b c : ℕ) : evaluate (t::ts) a b c h =
        (if t.a≤a ∧ t.b≤b ∧ t.c≤c then 1 else 0) * t.coefficients[h]! +
          evaluate ts a b c h := by
      simp [evaluate, ite_mul]
    simp only [eval_cons, Finset.sum_add_distrib, ← Finset.sum_mul, threshold, ih]
    rfl

private def totals (h u : ℕ) : ℕ :=
  let rows : List (List ℕ) :=
    [[3,0,0,0],[9,6,0,0],[27,54,6,0],[81,342,120,0],
     [243,1890,1350,60],[729,9774,11850,1464]]
  (rows[h]!)[u]!

private def coeff (ts : List Term) (h u : ℕ) : ℕ :=
  (ts.map fun t => if t.a+t.b+t.c = u then t.coefficients[h]! else 0).sum

private theorem coeff_checked (j : Fin 6) (i : Fin 4) :
    coeff terms (j.val+1) i.val = totals j.val i.val := by
  revert j i
  decide +kernel

private theorem collect (ts : List Term) (m h : ℕ)
    (hs : ∀ t ∈ ts, t.a+t.b+t.c < 4) :
    integrated ts m h = ∑ i : Fin 4, (m+2-i.val).choose 2 * coeff ts h i.val := by
  induction ts with
  | nil => simp [integrated,coeff]
  | cons t ts ih =>
    have hc := hs t (by simp)
    have hr := ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))
    let k : Fin 4 := ⟨t.a+t.b+t.c,hc⟩
    have one (i : Fin 4) :
        (m+2-i.val).choose 2 * (if t.a+t.b+t.c=i.val then t.coefficients[h]! else 0) =
          (if k=i then (m+2-i.val).choose 2 * t.coefficients[h]! else 0) := by
      by_cases eq : k=i
      · subst i; simp [k]
      · have ne : t.a+t.b+t.c ≠ i.val := fun hh => eq (Fin.ext hh)
        simp [eq,ne]
    have ec (i : Fin 4) : coeff (t::ts) h i.val =
        (if t.a+t.b+t.c=i.val then t.coefficients[h]! else 0) + coeff ts h i.val := by
      simp [coeff]
    simp only [ec, Nat.mul_add,one,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,
      if_true,← hr]
    rfl

private theorem integrate_polynomial (d : ℕ) (j : Fin 6) :
    (integrated terms (d+1) (j.val+1) : ℚ) = powerValue j.val (d+3) := by
  have hl : terms.all (fun t => t.a+t.b+t.c < 4) = true := by decide
  have cut₁ : d+1+2-1=d+2 := by omega
  have cut₂ : d+1+2-2=d+1 := by omega
  have cut₃ : d+1+2-3=d := by omega
  rw [collect terms _ _ (fun t ht => of_decide_eq_true (List.all_eq_true.mp hl t ht))]
  simp_rw [coeff_checked]
  rw [Fin.sum_univ_four]
  fin_cases j <;>
    norm_num [totals,cut₁,cut₂,cut₃,powerValue,powerData,Nat.cast_choose_two] <;> ring

end Clipped

/-- On every side at least three the six deletion-ratio power sums equal their explicit quadratics. -/
theorem power_sums_through_six (n : ℕ) (hn : 3 ≤ n) (j : Fin 6) :
    ((powerSums n 6)[j.val+1]! : ℚ) = powerValue j.val n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = (d+1)+2 := ⟨n-3, by omega⟩
  rw [powerSums_coordinate (d+1) 6 (j.val+1) (by have := j.isLt; omega)]
  have point (a : ℕ) (ha : a ∈ Finset.range (d+1+1)) (b : ℕ)
      (hb : b ∈ Finset.range (d+1+1-a)) :
      (ratio (d+1+2) (2*((d+1+2)*a+b)+1) [] 6)[j.val+1]! =
        Clipped.evaluate Clipped.terms a b (d+1-a-b) (j.val+1) := by
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have eq : a+b+(d+1-a-b)+2 = d+1+2 := by omega
    simpa only [eq] using (Clipped.root_entry a b (d+1-a-b)
      (⟨j.val+1,by have := j.isLt; omega⟩ : Fin 7))
  have eqsum := Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (point a ha)
  rw [eqsum,Clipped.sum_table _ _ _ (threshold_sum _)]
  have arg : ((d+1+2 : ℕ) : ℚ) = (d : ℚ)+3 := by push_cast; ring
  rw [arg]
  exact Clipped.integrate_polynomial d j

end Lozenge
