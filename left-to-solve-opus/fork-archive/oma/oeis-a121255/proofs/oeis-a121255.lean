import OMAStatements.S_oeis_a121255

/-!
# Proof notes for OEIS A121255

The proof is a transfer-matrix and minimal-polynomial argument. The walk counts are tabulated as
a 176-state transfer matrix (16 rail pairs times weights 0 to 10). The 16 start vectors generate
a 43-dimensional invariant subspace, on which the matrix has minimal polynomial
`λ^3 (λ - 1) (λ^2 - 3λ + 1)^2`; 16 kernel-checked computations certify this. Hence the weight-10
counts satisfy the order-4 recurrence, and with the first terms this gives the series identity and
the closed form `4 n F(2n-2)`.

Remark (not used in the proof): equivalently, the classical count `2 K(G - V(C))` over the `2n`
naphthalene perimeters, with `K = F(2n-2)`, gives `4 n F(2n-2)`.

We could not read the full text of Lukovits and Janezic 2004 (J. Chem. Inf. Comput. Sci.,
doi 10.1021/ci034240k), so a reviewer should check it for an earlier closed form.
-/

namespace OMA.A121255Aux

open OMA.S_oeis_a121255

theorem count_map_shift (l : List (Pair × ℕ)) (c : ℕ) (t : Pair) (d : ℕ) :
    (l.map fun v => (v.1, c + v.2)).count (t, d) = if c ≤ d then l.count (t, d - c) else 0 := by
  rw [List.count, List.countP_map]
  split_ifs with h
  · rw [List.count]
    apply List.countP_congr
    intro v _
    obtain ⟨v1, v2⟩ := v
    simp only [Function.comp_apply, beq_iff_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, by omega⟩
  · rw [List.countP_eq_zero]
    intro v _
    simp only [Function.comp_apply, beq_iff_eq, Prod.mk.injEq, not_and]
    intro _; omega

/-- Number of walks of length `n` from `s0` ending at state `t` with total weight `d`. -/
def Wk (t : Pair) : ℕ → Pair → ℕ → ℕ
  | 0, s0, d => if s0 = t ∧ d = 0 then 1 else 0
  | n + 1, s0, d => ((unitSteps s0).map fun u => if u.2 ≤ d then Wk t n u.1 (d - u.2) else 0).sum

theorem count_walks (t : Pair) (n : ℕ) : ∀ (s0 : Pair) (d : ℕ),
    (walks n s0).count (t, d) = Wk t n s0 d := by
  induction n with
  | zero =>
    intro s0 d
    simp only [walks, Wk, List.count_singleton]
    by_cases h : s0 = t ∧ d = 0
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [if_neg h]
      simp only [beq_iff_eq, Prod.mk.injEq, ite_eq_right_iff, one_ne_zero, imp_false]
      intro h1; exact h ⟨h1.1, h1.2.symm⟩
  | succ n ih =>
    intro s0 d
    simp only [walks, Wk, List.count_flatMap]
    congr 1
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply]
    rw [count_map_shift]
    split_ifs <;> simp [ih]

def edgesL : List (List (ℕ × ℕ)) := [[(0, 0), (3, 5), (12, 5), (15, 0), (0, 6), (12, 9), (0, 6), (3, 9), (0, 0)], [(1, 8), (13, 5), (1, 4)], [(2, 4), (14, 5), (2, 4)], [(0, 1), (3, 6), (12, 6), (15, 1), (0, 5), (3, 8)], [(4, 8), (7, 5), (4, 4)], [(5, 0)], [(6, 8)], [(4, 7), (7, 4)], [(8, 4), (11, 5), (8, 4)], [(9, 8)], [(10, 0)], [(8, 3), (11, 4)], [(0, 1), (3, 6), (12, 6), (15, 1), (0, 5), (12, 8)], [(1, 7), (13, 4)], [(2, 3), (14, 4)], [(0, 0), (3, 5), (12, 5), (15, 0)]]

def stepN (v : List (List ℕ)) : List (List ℕ) :=
  (List.range 16).map fun s0 => (List.range 11).map fun d =>
    ((edgesL.getD s0 []).map fun e => if e.2 ≤ d then (v.getD e.1 []).getD (d - e.2) 0 else 0).sum

def initN (t : ℕ) : List (List ℕ) :=
  (List.range 16).map fun s0 => (List.range 11).map fun d => if s0 = t ∧ d = 0 then 1 else 0

def VN (t : ℕ) : ℕ → List (List ℕ)
  | 0 => initN t
  | k + 1 => stepN (VN t k)

def ent (v : List (List ℕ)) (s0 d : ℕ) : ℕ := (v.getD s0 []).getD d 0

def chkN (t : ℕ) : Bool :=
  (List.range 16).all fun s0 => (List.range 11).all fun d =>
    ent (VN t 8) s0 d + 17 * ent (VN t 6) s0 d + 7 * ent (VN t 4) s0 d ==
      7 * ent (VN t 7) s0 d + 17 * ent (VN t 5) s0 d + ent (VN t 3) s0 d

theorem chk0 : chkN 0 = true := by decide +kernel

theorem chk1 : chkN 1 = true := by decide +kernel

theorem chk2 : chkN 2 = true := by decide +kernel

theorem chk3 : chkN 3 = true := by decide +kernel

theorem chk4 : chkN 4 = true := by decide +kernel

theorem chk5 : chkN 5 = true := by decide +kernel

theorem chk6 : chkN 6 = true := by decide +kernel

theorem chk7 : chkN 7 = true := by decide +kernel

theorem chk8 : chkN 8 = true := by decide +kernel

theorem chk9 : chkN 9 = true := by decide +kernel

theorem chk10 : chkN 10 = true := by decide +kernel

theorem chk11 : chkN 11 = true := by decide +kernel

theorem chk12 : chkN 12 = true := by decide +kernel

theorem chk13 : chkN 13 = true := by decide +kernel

theorem chk14 : chkN 14 = true := by decide +kernel

theorem chk15 : chkN 15 = true := by decide +kernel


theorem edges_eq : ∀ s0 : Pair, (unitSteps s0).map (fun u => (u.1.val, u.2)) = edgesL.getD s0.val [] := by
  decide +kernel

theorem chk_all (t : Pair) : chkN t.val = true := by
  fin_cases t
  exacts [chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, chk13,
    chk14, chk15]

theorem ent_init (t s0 d : ℕ) (hs : s0 < 16) (hd : d < 11) :
    ent (initN t) s0 d = if s0 = t ∧ d = 0 then 1 else 0 := by
  simp [ent, initN, List.getD_eq_getElem?_getD, hs, hd]

theorem ent_step (v : List (List ℕ)) (s0 d : ℕ) (hs : s0 < 16) (hd : d < 11) :
    ent (stepN v) s0 d =
      ((edgesL.getD s0 []).map fun e => if e.2 ≤ d then ent v e.1 (d - e.2) else 0).sum := by
  simp [ent, stepN, List.getD_eq_getElem?_getD, hs, hd]

theorem X_eq_ent (t : Pair) (n : ℕ) : ∀ (s0 : Pair) (d : ℕ), d ≤ 10 →
    Wk t n s0 d = ent (VN t.val n) s0.val d := by
  induction n with
  | zero =>
    intro s0 d hd
    rw [VN, ent_init _ _ _ s0.isLt (by omega), Wk]
    simp [Fin.val_inj]
  | succ n ih =>
    intro s0 d hd
    rw [VN, ent_step _ _ _ s0.isLt (by omega), Wk, ← edges_eq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply]
    split_ifs with h
    · exact ih _ _ (by omega)
    · rfl

theorem X_succ (t : Pair) (m : ℕ) (s0 : Pair) (d : ℕ) :
    (Wk t (m + 1) s0 d : ℤ) =
      ((unitSteps s0).map fun u => (if u.2 ≤ d then (Wk t m u.1 (d - u.2) : ℤ) else 0)).sum := by
  rw [Wk, Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  split_ifs <;> simp

/-- The difference operator applied to the walk counts. -/
def Yc (t : Pair) (n : ℕ) (s0 : Pair) (d : ℕ) : ℤ :=
  (Wk t (n + 4) s0 d : ℤ) - 6 * Wk t (n + 3) s0 d + 11 * Wk t (n + 2) s0 d - 6 * Wk t (n + 1) s0 d +
    Wk t n s0 d

theorem lin5 {α : Type*} (l : List α) (f1 f2 f3 f4 f5 : α → ℤ) :
    (l.map f1).sum - 6 * (l.map f2).sum + 11 * (l.map f3).sum - 6 * (l.map f4).sum +
      (l.map f5).sum = (l.map fun u => f1 u - 6 * f2 u + 11 * f3 u - 6 * f4 u + f5 u).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

theorem Yc_succ (t : Pair) (n : ℕ) (s0 : Pair) (d : ℕ) :
    Yc t (n + 1) s0 d =
      ((unitSteps s0).map fun u => (if u.2 ≤ d then Yc t n u.1 (d - u.2) else 0)).sum := by
  unfold Yc
  rw [show n + 1 + 4 = (n + 4) + 1 from rfl, show n + 1 + 3 = (n + 3) + 1 from rfl,
    show n + 1 + 2 = (n + 2) + 1 from rfl, X_succ, X_succ, X_succ, X_succ, X_succ, lin5]
  congr 1
  apply List.map_congr_left
  intro u _
  split_ifs <;> ring

theorem Yc_const (t : Pair) (n : ℕ) : ∀ (s0 : Pair) (d : ℕ), d ≤ 10 →
    Yc t (n + 4) s0 d = Yc t (n + 3) s0 d := by
  induction n with
  | zero =>
    intro s0 d hd
    have h := chk_all t
    simp only [chkN, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have h1 := h s0.val s0.isLt d (by omega)
    rw [← X_eq_ent t 8 s0 d hd, ← X_eq_ent t 6 s0 d hd, ← X_eq_ent t 4 s0 d hd,
      ← X_eq_ent t 7 s0 d hd, ← X_eq_ent t 5 s0 d hd, ← X_eq_ent t 3 s0 d hd] at h1
    unfold Yc
    norm_num
    have h2 : ((Wk t 8 s0 d + 17 * Wk t 6 s0 d + 7 * Wk t 4 s0 d : ℕ) : ℤ) =
        ((7 * Wk t 7 s0 d + 17 * Wk t 5 s0 d + Wk t 3 s0 d : ℕ) : ℤ) := by rw [h1]
    push_cast at h2
    linarith
  | succ n ih =>
    intro s0 d hd
    rw [show n + 1 + 4 = (n + 4) + 1 from rfl, show n + 1 + 3 = (n + 3) + 1 from rfl,
      Yc_succ, Yc_succ]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro u _
    split_ifs with h
    · exact ih _ _ (by omega)
    · rfl

theorem Yc_eq3 (t : Pair) (s0 : Pair) (d : ℕ) (hd : d ≤ 10) (n : ℕ) :
    Yc t (n + 3) s0 d = Yc t 3 s0 d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show n + 1 + 3 = n + 4 by ring, Yc_const t n s0 d hd, ih]

theorem circ_eq (m : ℕ) : circuits m 10 = ∑ s : Pair, (Wk s m s 10 : ℤ) := by
  unfold circuits
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [count_walks]

theorem diff_eq (n : ℕ) :
    difference (fun m => circuits m 10) n = ∑ s : Pair, Yc s n s 10 := by
  simp only [difference, circ_eq, Yc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]

def aN (m : ℕ) : ℤ := ((List.finRange 16).map fun s : Fin 16 => ((ent (VN s.val m) s.val 10 : ℕ) : ℤ)).sum

theorem aN_vals : (List.range 8).map aN = [0, 0, 8, 36, 128, 420, 1320, 4032] := by
  decide +kernel

theorem circ_aN (m : ℕ) : circuits m 10 = aN m := by
  rw [circ_eq, Fin.sum_univ_def, aN]
  congr 1
  apply List.map_congr_left
  intro s _
  rw [X_eq_ent s m s 10 (le_refl _)]

theorem circ_small : circuits 0 10 = 0 ∧ circuits 1 10 = 0 ∧ circuits 2 10 = 8 ∧
    circuits 3 10 = 36 ∧ circuits 4 10 = 128 ∧ circuits 5 10 = 420 ∧ circuits 6 10 = 1320 ∧
    circuits 7 10 = 4032 := by
  have h := aN_vals
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.cons.injEq, and_true] at h
  simp only [circ_aN]
  exact h

theorem diff_zero (n : ℕ) : difference (fun m => circuits m 10) n = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := circ_small
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n <;> simp [difference, h0, h1, h2, h3, h4, h5, h6]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [diff_eq]
    simp only [Yc_eq3 _ _ _ (le_refl 10)]
    rw [← diff_eq]
    simp [difference, h3, h4, h5, h6, h7]

end OMA.A121255Aux

namespace OMA.A121255Aux

open OMA.S_oeis_a121255 PowerSeries

theorem formula_succ (j : ℕ) : formula 0 (j + 1) = 4 * ((j : ℤ) + 1) * (Nat.fib (2 * j) : ℤ) := by
  simp [formula, stride]

theorem fib_two_mul_rec (j : ℕ) :
    (Nat.fib (2 * (j + 2)) : ℤ) = 3 * Nat.fib (2 * (j + 1)) - Nat.fib (2 * j) := by
  have h1 : Nat.fib (2 * j + 2) = Nat.fib (2 * j) + Nat.fib (2 * j + 1) := Nat.fib_add_two
  have h2 : Nat.fib (2 * j + 3) = Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) := Nat.fib_add_two
  have h3 : Nat.fib (2 * j + 4) = Nat.fib (2 * j + 2) + Nat.fib (2 * j + 3) := Nat.fib_add_two
  rw [show 2 * (j + 2) = 2 * j + 4 by ring, show 2 * (j + 1) = 2 * j + 2 by ring]
  push_cast [h3, h2, h1]
  ring

theorem formula_diff (n : ℕ) : difference (formula 0) n = 0 := by
  rcases n with _ | m
  · simp [difference, formula, stride, Nat.fib_add_two]
  · simp only [difference]
    rw [show m + 1 + 4 = (m + 4) + 1 by ring, show m + 1 + 3 = (m + 3) + 1 by ring,
      show m + 1 + 2 = (m + 2) + 1 by ring, show m + 1 + 1 = (m + 1) + 1 by ring,
      formula_succ, formula_succ, formula_succ, formula_succ, formula_succ]
    have e4 := fib_two_mul_rec (m + 2)
    have e3 := fib_two_mul_rec (m + 1)
    have e2 := fib_two_mul_rec m
    rw [show m + 2 + 2 = m + 4 by ring, show m + 2 + 1 = m + 3 by ring] at e4
    rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at e3
    rw [e4, e3, e2]
    push_cast
    ring

theorem circ_eq_formula : (fun n => circuits n 10) = formula 0 := by
  obtain ⟨h0, h1, h2, h3, -⟩ := circ_small
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n
      · rw [h0]; rfl
      · rw [h1]; simp [formula, stride]
      · rw [h2]; simp [formula, stride, Nat.fib_add_two]
      · rw [h3]; simp [formula, stride, Nat.fib_add_two]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have da := diff_zero k
      have df := formula_diff k
      simp only [difference] at da df
      have i3 := ih (k + 3) (by omega)
      have i2 := ih (k + 2) (by omega)
      have i1 := ih (k + 1) (by omega)
      have i0 := ih k (by omega)
      linarith

theorem series_eq : series 10 * (1 - 3 * X + X ^ 2) ^ 2 = 4 * X ^ 2 * (2 - 3 * X) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := circ_small
  have eL : series 10 * (1 - 3 * X + X ^ 2) ^ 2 =
      series 10 - 6 • (series 10 * X ^ 1) + 11 • (series 10 * X ^ 2) -
        6 • (series 10 * X ^ 3) + series 10 * X ^ 4 := by
    simp only [nsmul_eq_mul]; push_cast; ring
  have eR : (4 * X ^ 2 * (2 - 3 * X) : S) = 8 • X ^ 2 - 12 • X ^ 3 := by
    simp only [nsmul_eq_mul]; push_cast; ring
  rw [eL, eR]
  ext n
  simp only [map_sub, map_add, map_nsmul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
    series, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n <;> simp [h0, h1, h2, h3]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have da := diff_zero k
    simp only [difference] at da
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega)]
    rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
      show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_zero, sub_zero]
    linarith

end OMA.A121255Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a121255.main :=
  ⟨OMA.A121255Aux.diff_zero, OMA.A121255Aux.series_eq, OMA.A121255Aux.circ_eq_formula⟩
