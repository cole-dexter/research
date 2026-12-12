import Mathlib.Tactic

namespace PlanarTriangulation.MixedSubdivision.CoherentOptimizationAndApplications

/-! Selected calculations for Paper III. The statements below have their own explicit hypotheses.
The geometric completion theorem and simultaneous-lifting obstruction are proved in the paper.
The archived scalar comparisons give no joint realizability or approximation guarantee. -/

/-! Telescoping and comparisons of three path lengths -/

/-- The cycle equations for a common origin and strictly positive increments are inconsistent. -/
theorem arbitraryCycleTorqueObstruction {m : ℕ} (hm : 1 ≤ m)
    (w x y t d : Fin m → ℝ) (mux muy : ℝ)
    (ht : ∀ i, 0 < t i) (hd : ∀ i, 0 < d i)
    (heq : ∀ i : Fin m,
      w ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ - w i =
        mux * (x ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ - x i) +
        muy * (y ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ - y i) +
        t i * d i) :
    False := by
  let shift : Fin m ≃ Fin m :=
    { toFun := fun i => ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      left_inv := by
        intro ⟨i, hi⟩
        ext
        dsimp
        by_cases hlast : i + 1 = m
        · rw [hlast, Nat.mod_self, zero_add]
          have hi_eq : m - 1 = i := by omega
          rw [hi_eq]
          exact Nat.mod_eq_of_lt hi
        · have hlt : i + 1 < m := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have hrew : i + 1 + m - 1 = i + m := by omega
          rw [hrew, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hi
      right_inv := by
        intro ⟨i, hi⟩
        ext
        dsimp
        by_cases hzero : i = 0
        · subst hzero
          rw [zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
          have hrew : m - 1 + 1 = m := by omega
          rw [hrew, Nat.mod_self]
        · have hrew : i + m - 1 = (i - 1) + m := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < m)]
          have hrew2 : i - 1 + 1 = i := by omega
          rw [hrew2, Nat.mod_eq_of_lt hi] }
  have hsum_w : (∑ i : Fin m, (w (shift i) - w i)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp shift w, sub_self]
  have hsum_x : (∑ i : Fin m, (x (shift i) - x i)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp shift x, sub_self]
  have hsum_y : (∑ i : Fin m, (y (shift i) - y i)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp shift y, sub_self]
  have hsum_eq :
      (∑ i : Fin m, (w (shift i) - w i)) =
        mux * (∑ i : Fin m, (x (shift i) - x i)) +
        muy * (∑ i : Fin m, (y (shift i) - y i)) +
        (∑ i : Fin m, t i * d i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact heq i
  rw [hsum_w, hsum_x, hsum_y, mul_zero, mul_zero, zero_add, zero_add] at hsum_eq
  have hpos : 0 < ∑ i : Fin m, t i * d i := by
    have i0 : Fin m := ⟨0, by omega⟩
    exact Finset.sum_pos (fun i _ => mul_pos (ht i) (hd i)) ⟨i0, Finset.mem_univ i0⟩
  linarith

/-- For a perturbed polygon the positive top heights force a contradiction
after dividing each strict plane inequality by its own edge coefficient.
The permutation denotes the next index on the polygon. -/
theorem perturbedPolygonObstruction {ι : Type*} [Fintype ι] [Nonempty ι]
    (next : Equiv.Perm ι) (a b α β : ι → ℝ)
    (hb : ∀ i, 0 < b i)
    (hα : ∀ i, 0 < α i)
    (hcoef : ∀ i, 1 / α i < (1 + β (next i)) / α (next i))
    (hgap : ∀ i, α i * (a (next i) - a i) + (1 + β i) * b i < b (next i)) :
    False := by
  -- The divided gaps force a strict decrease of a potential.
  let g := fun i => a i - (1 + β i) * b i / α i
  have hdec : ∀ i, g (next i) < g i := by
    intro i
    have hg : a (next i) - a i + (1 + β i) * b i / α i < b (next i) / α i := by
      apply (lt_div_iff₀ (hα i)).2
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt (hα i)), mul_comm _ (α i)]
      exact hgap i
    have hc := mul_lt_mul_of_pos_right (hcoef i) (hb (next i))
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div] at hc
    dsimp only [g]
    linarith
  have hsum : (∑ i, g (next i)) < ∑ i, g i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hdec i)
  rw [Equiv.sum_comp next g] at hsum
  exact lt_irrefl _ hsum

#print axioms perturbedPolygonObstruction

/-- The two largest of three lengths sum to at least two thirds of their total.
The geometric question of retaining both paths requires additional constraints. -/
theorem twoPathTwoThirdsBound (L0 L1 L2 : ℕ) :
    2 * (L0 + L1 + L2) ≤ 3 * max (L0 + L1) (max (L1 + L2) (L2 + L0)) := by
  omega

/-- A positive signed area gives a strict midpoint between two interpolation weights. -/
theorem chordSeparationInterpolation {U0 U1 W0 W1 : ℝ}
    (hU0 : 0 < U0) (hU1 : 0 < U1) (harea : 0 < U0 * W1 - U1 * W0) :
    W0 / U0 < (W0 / U0 + W1 / U1) / 2 ∧
    (W0 / U0 + W1 / U1) / 2 < W1 / U1 := by
  have hlt : W0 / U0 < W1 / U1 := by
    rw [div_lt_div_iff₀ hU0 hU1]
    linarith
  constructor <;> linarith

/-- A positive multiple of squared distance is positive away from the base point. -/
theorem quadraticRegularizerStrictGap {eps ax ay bx by_ : ℝ}
    (heps : 0 < eps) (hne : ax ≠ bx ∨ ay ≠ by_) :
    0 < eps * ((ax - bx) ^ 2 + (ay - by_) ^ 2) := by
  rcases hne with hx | hy
  · have h1 : 0 < (ax - bx) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
    have h2 : 0 ≤ (ay - by_) ^ 2 := sq_nonneg _
    nlinarith
  · have h1 : 0 ≤ (ax - bx) ^ 2 := sq_nonneg _
    have h2 : 0 < (ay - by_) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
    nlinarith

/-! Auxiliary cardinality comparisons -/

/-- For two sizes at least three, six is the minimal possible sum. -/
theorem cardinalityPhaseDiagramDichotomy {nA nB : ℕ} (hA : 3 ≤ nA) (hB : 3 ≤ nB) :
    (nA + nB ≤ 6 ↔ nA = 3 ∧ nB = 3) ∧
    (¬ (nA = 3 ∧ nB = 3) ↔ 7 ≤ nA + nB) := by
  omega

/-- Compute the difference and ratio of two given counts. Realizing either count is a separate question. -/
theorem chamferedPolygonFiveSixthsPersistence {L q : ℕ} (hL : 1 ≤ L) (hq : 1 ≤ q) :
    6 * q * L - 5 * q * L = q * L ∧
    1 ≤ 6 * q * L - 5 * q * L ∧
    (5 * (q : ℝ) * (L : ℝ)) / (6 * (q : ℝ) * (L : ℝ)) = (5 : ℝ) / 6 := by
  have hsub : 6 * q * L - 5 * q * L = q * L := by
    have hadd : 6 * q * L = 5 * q * L + q * L := by ring
    rw [hadd, Nat.add_sub_cancel_left]
  have hpos : 1 ≤ q * L := Nat.mul_pos (by omega) (by omega)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hsub, by rw [hsub]; exact hpos, ?_⟩
  field_simp [hL0, hq0]

/-! Scalar calculations for maxima and graphs -/

/-- The maximum of two real numbers using a positive part. -/
theorem maxoutViaReluIdentity (a b : ℝ) :
    max a b = b + max 0 (a - b) := by
  by_cases h : b ≤ a
  · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · have hlt : a < b := lt_of_not_ge h
    rw [max_eq_right (le_of_lt hlt), max_eq_left (le_of_lt (sub_neg.mpr hlt)), add_zero]

/-- Euler arithmetic for the specified numbers of vertices and edges. -/
theorem maxoutLinearRegionEulerConservation (nA nB bA bB I : ℤ) :
    let V_G := (2 * nA - 2) + (2 * nB - 2) + I
    let E_G := (3 * nA - bA - 3) + (3 * nB - bB - 3) + 2 * I + (bA + bB)
    1 + E_G - V_G = nA + nB - 1 + I := by
  dsimp
  ring

/-- Substitute proposed counts into the affine-region formula. No counts are constructed here. -/
theorem maxoutPropellerExpressivityDeficit (L : ℕ) :
    ((3 * L + 1) + 3 - 1 + 5 * L = 8 * L + 3) ∧
    ((3 * L + 1) + 3 - 1 + 6 * L = 9 * L + 3) ∧
    ((9 * L + 3) - (8 * L + 3) = L) ∧
    ((3 * L + 1) + 3 - 1 + 4 * L = 7 * L + 3) := by
  omega

/-- Rearrange an assumed multichannel identity. -/
theorem multiChannelMaxoutConservation {V N k M_pairs : ℤ}
    (hmaster : M_pairs = V - N + k - 1) :
    V = N - k + 1 + M_pairs := by
  linarith

/-! Determinants and hypothetical price ties -/

/-- A nonzero determinant stays nonzero after multiplying by two positive factors. -/
theorem viroPuiseuxTransverseJacobian {dax day dbx dby ex ey : ℝ}
    (hex : 0 < ex) (hey : 0 < ey) (hdet : dax * dby - day * dbx ≠ 0) :
    ex * ey * (dax * dby - day * dbx) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (ne_of_gt hex) (ne_of_gt hey)) hdet

/-- The corresponding system of hypothetical valuation ties cannot hold around a cycle. -/
theorem walrasianNoArbitrageCycleObstruction {m : ℕ} (hm : 1 ≤ m)
    (vA bx by_ t d : Fin m → ℝ) (px py : ℝ)
    (ht : ∀ i, 0 < t i) (hd : ∀ i, 0 < d i)
    (hindiff : ∀ i : Fin m,
      vA ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ - vA i =
        px * (bx ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ - bx i) +
        py * (by_ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ - by_ i) -
        t i * d i) :
    False := by
  refine arbitraryCycleTorqueObstruction hm (fun i => -vA i) bx by_ t d (-px) (-py) ht hd ?_
  intro i
  have hi := hindiff i
  linarith
#print axioms arbitraryCycleTorqueObstruction
#print axioms twoPathTwoThirdsBound
#print axioms chordSeparationInterpolation
#print axioms quadraticRegularizerStrictGap
#print axioms cardinalityPhaseDiagramDichotomy
#print axioms chamferedPolygonFiveSixthsPersistence
#print axioms maxoutViaReluIdentity
#print axioms maxoutLinearRegionEulerConservation
#print axioms maxoutPropellerExpressivityDeficit
#print axioms multiChannelMaxoutConservation
#print axioms viroPuiseuxTransverseJacobian
#print axioms walrasianNoArbitrageCycleObstruction

end PlanarTriangulation.MixedSubdivision.CoherentOptimizationAndApplications
