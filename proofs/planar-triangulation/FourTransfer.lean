/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import Saturation
import Translation
import FourArithmetic

/-! Transfer a four-point sumset growth estimate to the registered planar triangulation bound. -/
namespace OMA.S_arxiv_1812_04117
open Set

private theorem noncollinear_three {A : Set (ℝ × ℝ)} (hA : A.Finite) (hcol : ¬ Collinear ℝ A) :
    3 ≤ A.ncard := by
  by_contra! hsmall
  obtain hz | ho | ht : A.ncard = 0 ∨ A.ncard = 1 ∨ A.ncard = 2 := by omega
  · rw [(Set.ncard_eq_zero hA).mp hz] at hcol
    exact hcol (collinear_empty ℝ (ℝ × ℝ))
  · obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp ho
    exact hcol (collinear_singleton ℝ a)
  · obtain ⟨a, b, _, rfl⟩ := Set.ncard_eq_two.mp ht
    exact hcol (collinear_pair ℝ a b)

/-- The scalar part, including the sign needed before taking square roots. -/
private theorem four_sqrt {n i x y : ℝ} (hn : 3 ≤ n) (hi : 0 ≤ i)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hin : i ≤ n) (hni : n ≤ i+y)
    (hxbound : 6*n+3*x ≤ x^2+6) (hybound : 6*i+3*y ≤ y^2+6) :
    √(n+i-2) + √3 ≤ √(n+x+i+y-2) := by
  have nonneg : 0 ≤ n+i-2 := by linarith
  have hsq := FourPointArithmetic.four_arithmetic hx hy hin hni (by linarith) (by linarith)
  have hroot : (2*√(n+i-2)*√3)^2 = 12*(n+i-2) := by
    simp only [mul_pow, Real.sq_sqrt nonneg, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have hadd : 2*√(n+i-2)*√3 ≤ x+y-3 :=
    le_of_sq_le_sq (hroot.trans_le hsq) (by linarith)
  apply Real.le_sqrt_of_sq_le
  nlinarith [Real.sq_sqrt nonneg, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

/-- For a four-point summand with exactly one occupied interior point, a uniform
    lower bound on finite sumset growth implies the official triangulation inequality. -/
theorem four_point_of_growth {A B : Set (ℝ × ℝ)} (hA : A.Finite) (hB : B.Finite)
    (hcol : ¬ Collinear ℝ A) (hBfour : B.ncard = 4)
    (hBint : (B ∩ interior (convexHull ℝ B)).ncard = 1)
    (growth : ∀ X : Set (ℝ × ℝ), X.Finite → X.Nonempty →
      let g := (Set.image2 (· + ·) X B).ncard - X.ncard
      3 ≤ g ∧ 6*X.ncard+3*g ≤ g^2+6) :
    Real.sqrt (tr A) + Real.sqrt (tr B) ≤ Real.sqrt (tr (Set.image2 (· + ·) A B)) := by
  let I := A ∩ interior (convexHull ℝ A)
  let C := Set.image2 (· + ·) A B
  let J := C ∩ interior (convexHull ℝ C)
  let n := A.ncard
  let i := I.ncard
  let x := C.ncard-n
  let y := J.ncard-i
  have hC : C.Finite := hA.image2 _ hB
  have hI : I.Finite := hA.subset inter_subset_left
  have hJ : J.Finite := hC.subset inter_subset_left
  have hn : 3 ≤ n := noncollinear_three hA hcol
  have hAne : A.Nonempty := (Set.ncard_pos hA).mp (by change 0 < n; omega)
  have hBne : (B ∩ interior (convexHull ℝ B)).Nonempty :=
    (Set.ncard_pos (hB.subset inter_subset_left)).mp (by omega)
  have hin : i ≤ n := Set.ncard_le_ncard inter_subset_left hA
  -- Adding the interior point of B sends every point of A into J.
  have hnJ : n ≤ J.ncard := by
    have t := PlanarSumInterior.interior_pair_card_lower hB hA
      (X := B ∩ interior (convexHull ℝ B)) (Y := A) Set.Subset.rfl Set.Subset.rfl hBne hAne
    rw [hBint, MinkowskiCompletion.swap_sumset B A] at t
    change 1+n-1 ≤ J.ncard at t
    omega
  have hjcard : i+y = J.ncard := Nat.add_sub_of_le (hin.trans hnJ)
  have hni : n ≤ i+y := hjcard ▸ hnJ
  obtain ⟨hx, hxbound⟩ : 3 ≤ x ∧ 6*n+3*x ≤ x^2+6 := growth A hA hAne
  have hccard : n+x = C.ncard := Nat.add_sub_of_le (by dsimp [x] at hx; omega)
  -- Growth of the occupied interior of A is a lower bound for the gain inside J.
  have hyall : 3 ≤ y ∧ 6*i+3*y ≤ y^2+6 := by
    by_cases hi : i = 0
    · have hy : 3 ≤ y := by omega
      refine ⟨hy, ?_⟩
      rw [hi]
      nlinarith [Nat.mul_le_mul_right y hy]
    · have hIne : I.Nonempty := (Set.ncard_pos hI).mp (by change 0 < i; omega)
      let g := (Set.image2 (· + ·) I B).ncard-i
      obtain ⟨hg, hb⟩ : 3 ≤ g ∧ 6*i+3*g ≤ g^2+6 := growth I hI hIne
      have hm : (Set.image2 (· + ·) I B).ncard ≤ J.ncard := Set.ncard_le_ncard
        (PlanarSumInterior.interior_pair_sums_subset (A := A) (B := B)
          (X := I) (Y := B) Set.Subset.rfl Set.Subset.rfl) hJ
      have hgy : g ≤ y := Nat.sub_le_sub_right hm i
      refine ⟨hg.trans hgy, ?_⟩
      have hmono : 3*y+g^2 ≤ y^2+3*g := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgy
        rw [hd]
        nlinarith [Nat.mul_le_mul_right d hg]
      omega
  obtain ⟨hy, hybound⟩ := hyall
  have result := four_sqrt (n := (n:ℝ)) (i := (i:ℝ)) (x := (x:ℝ)) (y := (y:ℝ))
    (by exact_mod_cast hn) (by positivity) (by exact_mod_cast hx) (by exact_mod_cast hy)
    (by exact_mod_cast hin) (by exact_mod_cast hni) (by exact_mod_cast hxbound) (by exact_mod_cast hybound)
  have tA : tr A = (n:ℝ) + i - 2 := tr_eq_ncard_add_interior hA
  have tB : tr B = 3 := by rw [tr_eq_ncard_add_interior hB, hBfour, hBint]; norm_num
  have tC : tr C = (n:ℝ) + x + i + y - 2 := by
    rw [tr_eq_ncard_add_interior hC]
    change (C.ncard:ℝ) + J.ncard - 2 = _
    rw [← hccard, ← hjcard]
    push_cast
    ring
  change √(tr A) + √(tr B) ≤ √(tr C)
  rwa [tA,tB,tC]

#print axioms four_point_of_growth
end OMA.S_arxiv_1812_04117
