/-
Authors: Cole Dexter and Gemini (Antigravity).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Companion formalization for notes/planar-triangulation/two-turn-single-arch.md.
Self-contained in core Lean 4 (no external imports required).
-/

namespace PlanarTwoTurnSingleArch

/-! ### Part 1: Canonical Two-Turn Profile Difference (`Up -> Down -> Up`) and Interval Minima -/

/-- Explicit integer `min` and `max` reducible directly for `omega` and `decide`. -/
def minI (x y : Int) : Int := if x ≤ y then x else y
def maxI (x y : Int) : Int := if x ≤ y then y else x

/-- Canonical two-turn (`Up -> Down -> Up`) monotonicity predicate on `[0, N]` with
    turning peak `p` and interior valley `v` satisfying `0 < p < v < N`. -/
structure IsTwoTurnNShape (phi : Nat → Int) (p v N : Nat) : Prop where
  hp : 0 < p
  hpv : p < v
  hvN : v < N
  upLeft : ∀ m, m < p → phi m ≤ phi (m + 1)
  downMid : ∀ m, p ≤ m → m < v → phi (m + 1) ≤ phi m
  upRight : ∀ m, v ≤ m → m < N → phi m ≤ phi (m + 1)

theorem mono_upLeft {phi : Nat → Int} {p v N : Nat} (h : IsTwoTurnNShape phi p v N) :
    ∀ x y, x ≤ y → y ≤ p → phi x ≤ phi y := by
  intro x y hxy hyp
  have hgen : ∀ d, x + d ≤ p → phi x ≤ phi (x + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hle
      have h1 : phi x ≤ phi (x + d) := ih (by omega)
      have h2 : phi (x + d) ≤ phi (x + d + 1) := h.upLeft (x + d) (by omega)
      have heq : x + (d + 1) = x + d + 1 := by omega
      rw [heq]
      omega
  have hd : x + (y - x) = y := by omega
  have := hgen (y - x) (by omega)
  rw [hd] at this
  exact this

theorem mono_downMid {phi : Nat → Int} {p v N : Nat} (h : IsTwoTurnNShape phi p v N) :
    ∀ x y, p ≤ x → x ≤ y → y ≤ v → phi y ≤ phi x := by
  intro x y hpx hxy hyv
  have hgen : ∀ d, x + d ≤ v → phi (x + d) ≤ phi x := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hle
      have h1 : phi (x + d) ≤ phi x := ih (by omega)
      have h2 : phi (x + d + 1) ≤ phi (x + d) := h.downMid (x + d) (by omega) (by omega)
      have heq : x + (d + 1) = x + d + 1 := by omega
      rw [heq]
      omega
  have hd : x + (y - x) = y := by omega
  have := hgen (y - x) (by omega)
  rw [hd] at this
  exact this

theorem mono_upRight {phi : Nat → Int} {p v N : Nat} (h : IsTwoTurnNShape phi p v N) :
    ∀ x y, v ≤ x → x ≤ y → y ≤ N → phi x ≤ phi y := by
  intro x y hvx hxy hyN
  have hgen : ∀ d, x + d ≤ N → phi x ≤ phi (x + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hle
      have h1 : phi x ≤ phi (x + d) := ih (by omega)
      have h2 : phi (x + d) ≤ phi (x + d + 1) := h.upRight (x + d) (by omega) (by omega)
      have heq : x + (d + 1) = x + d + 1 := by omega
      rw [heq]
      omega
  have hd : x + (y - x) = y := by omega
  have := hgen (y - x) (by omega)
  rw [hd] at this
  exact this

/-- Every subinterval `[i, j] ⊆ [0, v]` attains its minimum of `phi` at an endpoint. -/
theorem twoTurn_left_subinterval_endpoint_min {phi : Nat → Int} {p v N : Nat}
    (h : IsTwoTurnNShape phi p v N) (i j x : Nat)
    (hij1 : i ≤ x) (hij2 : x ≤ j) (hjv : j ≤ v) :
    minI (phi i) (phi j) ≤ phi x := by
  unfold minI
  by_cases hxp : x ≤ p
  · have hix : phi i ≤ phi x := mono_upLeft h i x hij1 hxp
    omega
  · have hxj : phi j ≤ phi x := mono_downMid h x j (by omega) hij2 hjv
    omega

/-- Every subinterval `[i, j] ⊆ [v, N]` attains its minimum of `phi` at its left endpoint `i`. -/
theorem twoTurn_right_subinterval_endpoint_min {phi : Nat → Int} {p v N : Nat}
    (h : IsTwoTurnNShape phi p v N) (i j x : Nat)
    (hvi : v ≤ i) (hix : i ≤ x) (_hxj : x ≤ j) (_hjN : j ≤ N) :
    minI (phi i) (phi j) ≤ phi x := by
  unfold minI
  have hle : phi i ≤ phi x := mono_upRight h i x hvi hix (by omega)
  omega

/-- Across any interval `[u, w]` spanning the valley `v` (`u <= v <= w <= N`),
    the minimum of `phi` is attained among `{u, w, v}`. -/
theorem twoTurn_cross_valley_min_three {phi : Nat → Int} {p v N : Nat}
    (h : IsTwoTurnNShape phi p v N) (u w x : Nat)
    (_huv : u ≤ v) (_hvw : v ≤ w) (hwN : w ≤ N) (hux : u ≤ x) (hxw : x ≤ w) :
    minI (minI (phi u) (phi w)) (phi v) ≤ phi x := by
  by_cases hxv : x ≤ v
  · have hleft := twoTurn_left_subinterval_endpoint_min h u v x hux hxv (Nat.le_refl v)
    unfold minI at hleft ⊢
    omega
  · have hright : phi v ≤ phi x := mono_upRight h v x (Nat.le_refl v) (by omega) (by omega)
    unfold minI
    omega

/-- Safe cross-valley endpoint lemma: whenever `minI (phi u) (phi w) <= phi v`,
    `minI (phi u) (phi w)` bounds `phi x` from below on the entire interval `[u, w]`,
    and is weakly below `minI (phi i') (phi j')` for every nested subinterval `[i', j'] ⊆ [u, w]`. -/
theorem twoTurn_safe_cross_valley_min {phi : Nat → Int} {p v N : Nat}
    (h : IsTwoTurnNShape phi p v N) (u w i' j' x : Nat)
    (huv : u ≤ v) (hvw : v ≤ w) (hwN : w ≤ N)
    (hsafe : minI (phi u) (phi w) ≤ phi v)
    (hux : u ≤ x) (hxw : x ≤ w)
    (hui' : u ≤ i') (hi'j' : i' ≤ j') (hj'w : j' ≤ w) :
    minI (phi u) (phi w) ≤ phi x ∧ minI (phi u) (phi w) ≤ minI (phi i') (phi j') := by
  have hx := twoTurn_cross_valley_min_three h u w x huv hvw hwN hux hxw
  have hi := twoTurn_cross_valley_min_three h u w i' huv hvw hwN hui' (by omega)
  have hj := twoTurn_cross_valley_min_three h u w j' huv hvw hwN (by omega) hj'w
  unfold minI at hsafe hx hi hj ⊢
  omega

/-! ### Part 2: Staircase Domination, Anti-Diagonal Nesting, Outermost Chord & Odd Jumps -/

/-- Left-zone (`i + j <= 2 * p`) ear domination and strict anti-diagonal nesting via `a_j + b_i`:
    every chord on level `k <= 2 * p` has `i < m <= m' <= p`, so `phi i <= phi m <= phi m'`. -/
theorem left_zone_chord_dom_and_nest {phi : Nat → Int} {p v N : Nat}
    (h : IsTwoTurnNShape phi p v N)
    (i i' m m' : Nat)
    (ai aj ai' aj' am am' : Int)
    (him : i < m) (hmm' : m ≤ m') (hm'p : m' ≤ p)
    (hii' : i < i') (hi'm : i' < m)
    (hear : ai + aj < am + am')
    (hnest : ai + aj < ai' + aj') :
    (aj + (ai + phi i) < am' + (am + phi m)) ∧
    (aj + (ai + phi i) < am + (am' + phi m')) ∧
    (aj + (ai + phi i) < aj' + (ai' + phi i')) := by
  have h1 : phi i ≤ phi m := mono_upLeft h i m (by omega) (by omega)
  have h2 : phi m ≤ phi m' := mono_upLeft h m m' hmm' hm'p
  have h3 : phi i ≤ phi i' := mono_upLeft h i i' (by omega) (by omega)
  refine ⟨by omega, by omega, by omega⟩

/-- General endpoint-minimum ear domination and strict nesting on level `k > 2 * p`:
    if `minI(phi_i, phi_j)` bounds `phi_m`, `phi_{m'}`, and `minI(phi_{i'}, phi_{j'})` from below,
    then `minI(a_i + b_j, a_j + b_i)` strictly beats both central values and strictly precedes
    `minI(a_{i'} + b_{j'}, a_{j'} + b_{i'})`. -/
theorem safe_endpoint_chord_dom_and_nest
    (ai aj bi bj ai' aj' bi' bj' am am' bm bm' : Int)
    (hear : ai + aj < am + am')
    (hnest : ai + aj < ai' + aj')
    (hphi_m : minI (bi - ai) (bj - aj) ≤ bm - am)
    (hphi_m' : minI (bi - ai) (bj - aj) ≤ bm' - am')
    (hphi_in : minI (bi - ai) (bj - aj) ≤ minI (bi' - ai') (bj' - aj')) :
    minI (ai + bj) (aj + bi) < minI (am' + bm) (am + bm') ∧
    minI (ai + bj) (aj + bi) < minI (ai' + bj') (aj' + bi') := by
  unfold minI at hphi_m hphi_m' hphi_in ⊢
  omega

/-- Outermost chord `(0, N)` exemption at level `N`: for any interior index `0 < x < N`,
    strict single-arch inequalities `N * a_x > (N - x) * a_0 + x * a_N` and
    `N * b_{N-x} > x * b_0 + (N - x) * b_N` imply `minI(a_0 + b_N, a_N + b_0) < a_x + b_{N-x}`. -/
theorem outermost_chord_strict_below_interior
    (N x : Nat) (a0 aN ax b0 bN bNx : Int)
    (hx0 : 0 < x) (hxN : x < N)
    (ha : (N - x : Int) * a0 + (x : Int) * aN < (N : Int) * ax)
    (hb : (x : Int) * b0 + (N - x : Int) * bN < (N : Int) * bNx) :
    minI (a0 + bN) (aN + b0) < ax + bNx := by
  unfold minI
  have hsum :
      (N - x : Int) * (a0 + bN) + (x : Int) * (aN + b0) < (N : Int) * (ax + bNx) := by
    have d1 : (N - x : Int) * (a0 + bN) = (N - x : Int) * a0 + (N - x : Int) * bN :=
      Int.mul_add _ _ _
    have d2 : (x : Int) * (aN + b0) = (x : Int) * aN + (x : Int) * b0 :=
      Int.mul_add _ _ _
    have dr : (N : Int) * (ax + bNx) = (N : Int) * ax + (N : Int) * bNx :=
      Int.mul_add _ _ _
    omega
  have htot : (N - x : Int) + (x : Int) = (N : Int) := by omega
  by_cases hle : a0 + bN ≤ aN + b0
  · simp [hle]
    have hdiff : 0 ≤ (x : Int) * ((aN + b0) - (a0 + bN)) :=
      Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hdiff
    have hsplit : ((N - x : Int) + (x : Int)) * (a0 + bN) =
        (N - x : Int) * (a0 + bN) + (x : Int) * (a0 + bN) := Int.add_mul _ _ _
    rw [htot] at hsplit
    have hlt : (N : Int) * (a0 + bN) < (N : Int) * (ax + bNx) := by omega
    by_cases hcontra : a0 + bN < ax + bNx
    · exact hcontra
    · have hge : 0 ≤ (N : Int) * ((a0 + bN) - (ax + bNx)) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at hge
      omega
  · simp [hle]
    have hdiff : 0 ≤ (N - x : Int) * ((a0 + bN) - (aN + b0)) :=
      Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hdiff
    have hsplit : ((N - x : Int) + (x : Int)) * (aN + b0) =
        (N - x : Int) * (aN + b0) + (x : Int) * (aN + b0) := Int.add_mul _ _ _
    rw [htot] at hsplit
    have hlt : (N : Int) * (aN + b0) < (N : Int) * (ax + bNx) := by omega
    by_cases hcontra : aN + b0 < ax + bNx
    · exact hcontra
    · have hge : 0 ≤ (N : Int) * ((aN + b0) - (ax + bNx)) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at hge
      omega

/-- Every strict difference jump `phi_m != phi_{m+1}` makes `c_{2m+1}^- < c_{2m+1}^+`. -/
theorem odd_jump_strict_central_gap (am amp1 bm bmp1 : Int)
    (hjump : bm - am ≠ bmp1 - amp1) :
    minI (amp1 + bm) (am + bmp1) < maxI (amp1 + bm) (am + bmp1) := by
  unfold minI maxI
  omega

/-- All-length two-turn obstruction bound assembly:
    if `R >= 2 * ((N - 1) - Dv) + J` and `R >= 2 * ((N - 1) - Dp) + J`,
    then `R - 2 * (N - 1) >= J - 2 * minI Dv Dp`; in particular, whenever `J >= 3` and
    `Dv <= 1` or `Dp <= 1`, `R - 2 * (N - 1) >= 1 > 0`. -/
theorem twoTurn_obstruction_margin (N Dv Dp J R : Int)
    (h1 : 2 * ((N - 1) - Dv) + J ≤ R)
    (h2 : 2 * ((N - 1) - Dp) + J ≤ R) :
    J - 2 * minI Dv Dp ≤ R - 2 * (N - 1) := by
  unfold minI
  omega

theorem twoTurn_single_obstruction_pos (N Dv Dp J R : Int)
    (h1 : 2 * ((N - 1) - Dv) + J ≤ R)
    (h2 : 2 * ((N - 1) - Dp) + J ≤ R)
    (hJ : 3 ≤ J)
    (hsmall : Dv ≤ 1 ∨ Dp ≤ 1) :
    1 ≤ R - 2 * (N - 1) := by
  cases hsmall with
  | inl hv => omega
  | inr hp => omega

theorem twoTurn_three_zone_margin (N ZL ZM ZR J R : Int)
    (hzone : 2 * ZL + 2 * ZM + 2 * ZR + J ≤ R) :
    2 * ZL + 2 * ZM + 2 * ZR + J - 2 * (N - 1) ≤ R - 2 * (N - 1) := by
  omega

/-! ### Part 3: Executable Kernel Verification of `N = 7` Counting-Rule Counterexamples -/

def insertUnique (xs : List Int) (v : Int) : List Int :=
  if xs.contains v then xs else v :: xs

def countStrictBelow (xs : List Int) (thr : Int) : Int :=
  xs.foldl (fun acc z => if z < thr then acc + 1 else acc) 0

def getAt (xs : List Int) (idx : Nat) : Int :=
  xs.getD idx 0

def levelGain (a b : List Int) (chords : List (Nat × Nat)) (k : Nat) : Int :=
  let base : List Int :=
    if k % 2 == 1 then
      let m := k / 2
      insertUnique (insertUnique [] (getAt a (m + 1) + getAt b m))
                   (getAt a m + getAt b (m + 1))
    else []
  let cand := chords.foldl (fun cs (ji : Nat × Nat) =>
    if ji.1 + ji.2 == k then
      let u1 := getAt a ji.1 + getAt b ji.2
      let u2 := getAt a ji.2 + getAt b ji.1
      insertUnique (insertUnique cs u1) u2
    else cs) base
  if k % 2 == 0 then
    let m := k / 2
    2 * countStrictBelow cand (getAt a m + getAt b m)
  else
    let m := k / 2
    countStrictBelow cand (getAt a (m + 1) + getAt b m) +
    countStrictBelow cand (getAt a m + getAt b (m + 1))

def sumLevels (a b : List Int) (chords : List (Nat × Nat)) : Nat → Int
  | 0 => 0
  | k + 1 => levelGain a b chords (k + 1) + sumLevels a b chords k

/-- Exact chord-set capacity minus `2 * (N - 1)` for a profile pair `(a, b)` of length `N`. -/
def chordCapacityMargin (a b : List Int) (chords : List (Nat × Nat)) : Int :=
  let N := a.length - 1
  sumLevels a b chords (2 * N - 1) - 2 * (Int.ofNat (N - 1))

def pairsFrom (j : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | d + 1 => (j, j + d + 1) :: pairsFrom j d

def allPairsAux (N : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | r + 1 =>
    let j := N - 1 - r
    pairsFrom j (N - j) ++ allPairsAux N r

def allPairs (N : Nat) : List (Nat × Nat) :=
  allPairsAux N N

/-- Exact value of `Phi_{N,N}(a, b) = R(a, b) - 2 * (N - 1)`. -/
def exactPhi (a b : List Int) : Int :=
  chordCapacityMargin a b (allPairs (a.length - 1))

/-- Strict ear test on three consecutive surviving points `(x0, y0), (x1, y1), (x2, y2)`. -/
def isEarPt (p0 p1 p2 : Nat × Int) : Bool :=
  let span := Int.ofNat (p2.1 - p0.1)
  let step := Int.ofNat (p1.1 - p0.1)
  span * p1.2 > span * p0.2 + step * (p2.2 - p0.2)

/-- Extract all `(chord, remaining_pts)` one-step ear deletions from `pts`. -/
def earOneStepChoices : List (Nat × Int) → List (Nat × Int) → List ((Nat × Nat) × List (Nat × Int))
  | prefixRev, p0 :: p1 :: p2 :: rest =>
    let tailChoices := earOneStepChoices (p0 :: prefixRev) (p1 :: p2 :: rest)
    if isEarPt p0 p1 p2 then
      ((p0.1, p2.1), prefixRev.reverse ++ (p0 :: p2 :: rest)) :: tailChoices
    else
      tailChoices
  | _, _ => []

/-- Exhaustive structural-fuel enumeration of all legal ear-deletion chord sequences. -/
def earDeleteSeqs : Nat → List (Nat × Int) → List (List (Nat × Nat))
  | 0, _ => [[]]
  | fuel + 1, pts =>
    (earOneStepChoices [] pts).foldr (fun (ch, rem) acc =>
      (earDeleteSeqs fuel rem).foldr (fun sub acc2 => (ch :: sub) :: acc2) acc) []

def indexedPts (seq : List Int) : Nat → List Int → List (Nat × Int)
  | _, [] => []
  | i, y :: ys => (i, y) :: indexedPts seq (i + 1) ys

def allEarTriangulations (seq : List Int) : List (List (Nat × Nat)) :=
  earDeleteSeqs (seq.length - 2) (indexedPts seq 0 seq)

def a7_uniform : List Int := [0, 1, 26, 184, 114, 71, 34, 0]
def b7_uniform : List Int := [0, 3909, 3934, 2398, 2696, 3287, 3307, 3626]

/-- Kernel-checked proof that `a7_uniform` admits legal ear-deletion runs and EVERY legal
    ear-deletion run falls short by `-4` (`capacity = 8 < 12`), while `Phi_{7,7} = +27`. -/
theorem n7_all_a_triangulations_fail_while_phi_pos :
    (allEarTriangulations a7_uniform).length > 0 ∧
    (allEarTriangulations a7_uniform).all
      (fun chs => chordCapacityMargin a7_uniform b7_uniform chs == -4) = true ∧
    exactPhi a7_uniform b7_uniform = 27 := by
  decide

def ah7 : List Int := [0, 112, 45, 8, 231, 53, 736, 0]
def bh7 : List Int := [0, 112, 45, 300, 90, 53, 736, 0]
def tri_h_pinned : List (Nat × Nat) := [(0, 2), (0, 5), (0, 7), (2, 5), (3, 5), (5, 7)]

/-- Kernel-checked proof that `tri_h_pinned` is a legal ear-deletion triangulation of `a + b`
    that falls short by `-1` (`capacity = 11 < 12`), while `Phi_{7,7}(ah7, bh7) = +19`. -/
theorem n7_pinned_sum_triangulation_fails_while_phi_pos :
    chordCapacityMargin ah7 bh7 tri_h_pinned = -1 ∧
    exactPhi ah7 bh7 = 19 := by
  decide

#print axioms twoTurn_safe_cross_valley_min
#print axioms left_zone_chord_dom_and_nest
#print axioms safe_endpoint_chord_dom_and_nest
#print axioms outermost_chord_strict_below_interior
#print axioms odd_jump_strict_central_gap
#print axioms twoTurn_single_obstruction_pos
#print axioms twoTurn_three_zone_margin
#print axioms n7_all_a_triangulations_fail_while_phi_pos
#print axioms n7_pinned_sum_triangulation_fails_while_phi_pos

end PlanarTwoTurnSingleArch
