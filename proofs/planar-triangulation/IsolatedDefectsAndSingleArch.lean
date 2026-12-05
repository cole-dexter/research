/-
Authors: Cole Dexter and Gemini (Antigravity).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Companion formalization for notes/planar-triangulation/isolated-defects-and-single-arch.md.
Self-contained in core Lean 4 (no external imports required).
-/

namespace PlanarIsolatedAndSingleArch

/-- Sum of an integer sequence `g` over `[lo, lo + len)`. -/
def rangeSum (g : Nat → Int) (lo : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => g lo + rangeSum g (lo + 1) len

theorem rangeSum_zero (g : Nat → Int) (lo : Nat) :
    rangeSum g lo 0 = 0 := rfl

theorem rangeSum_one (g : Nat → Int) (lo : Nat) :
    rangeSum g lo 1 = g lo := by
  simp [rangeSum]

theorem rangeSum_two (g : Nat → Int) (lo : Nat) :
    rangeSum g lo 2 = g lo + g (lo + 1) := by
  simp [rangeSum]

theorem rangeSum_append (g : Nat → Int) (lo m n : Nat) :
    rangeSum g lo (m + n) = rangeSum g lo m + rangeSum g (lo + m) n := by
  induction m generalizing lo with
  | zero => simp [rangeSum]
  | succ m ih =>
    have hshift : lo + 1 + m = lo + (m + 1) := by omega
    rw [Nat.succ_add, rangeSum, ih (lo + 1), hshift, rangeSum]
    omega

theorem rangeSum_even_nonneg (g : Nat → Int) (lo m : Nat)
    (hadj : ∀ j, lo ≤ j → j + 1 < lo + 2 * m → 0 ≤ g j + g (j + 1)) :
    0 ≤ rangeSum g lo (2 * m) := by
  induction m generalizing lo with
  | zero => simp [rangeSum]
  | succ m ih =>
    have hpair : 0 ≤ g lo + g (lo + 1) := hadj lo (Nat.le_refl lo) (by omega)
    have htail : 0 ≤ rangeSum g (lo + 2) (2 * m) :=
      ih (lo + 2) (fun j hj1 hj2 => hadj j (by omega) (by omega))
    have hstep : 2 * (m + 1) = 2 + 2 * m := by omega
    rw [hstep, rangeSum_append, rangeSum_two]
    omega

theorem rangeSum_odd_ge_first (g : Nat → Int) (lo m : Nat)
    (hadj : ∀ j, lo ≤ j → j + 1 < lo + (2 * m + 1) → 0 ≤ g j + g (j + 1)) :
    g lo ≤ rangeSum g lo (2 * m + 1) := by
  have htail : 0 ≤ rangeSum g (lo + 1) (2 * m) :=
    rangeSum_even_nonneg g (lo + 1) m (fun j hj1 hj2 => hadj j (by omega) (by omega))
  have hsplit : 2 * m + 1 = 1 + 2 * m := by omega
  rw [hsplit, rangeSum_append, rangeSum_one]
  omega

theorem rangeSum_odd_ge_last (g : Nat → Int) (lo m : Nat)
    (hadj : ∀ j, lo ≤ j → j + 1 < lo + (2 * m + 1) → 0 ≤ g j + g (j + 1)) :
    g (lo + 2 * m) ≤ rangeSum g lo (2 * m + 1) := by
  have hinit : 0 ≤ rangeSum g lo (2 * m) :=
    rangeSum_even_nonneg g lo m (fun j hj1 hj2 => hadj j hj1 (by omega))
  rw [rangeSum_append g lo (2 * m) 1, rangeSum_one]
  omega

/-- Any interval `[lo, lo + len)` of arbitrary parity has nonnegative sum if adjacent pairs
    are nonnegative and either `len = 0` or the first entry `g lo` is nonnegative. -/
theorem rangeSum_nonneg_of_first_nonneg (g : Nat → Int) (lo len : Nat)
    (hadj : ∀ j, lo ≤ j → j + 1 < lo + len → 0 ≤ g j + g (j + 1))
    (hfirst : 0 < len → 0 ≤ g lo) :
    0 ≤ rangeSum g lo len := by
  by_cases hpar : len % 2 = 0
  · have hm : len = 2 * (len / 2) := by omega
    rw [hm]
    exact rangeSum_even_nonneg g lo (len / 2) (fun j hj1 hj2 => hadj j hj1 (by omega))
  · have hm : len = 2 * (len / 2) + 1 := by omega
    have h0 : 0 ≤ g lo := hfirst (by omega)
    rw [hm]
    have hge := rangeSum_odd_ge_first g lo (len / 2) (fun j hj1 hj2 => hadj j hj1 (by omega))
    omega

/-- Symmetric version when the last entry `g (lo + len - 1)` is nonnegative. -/
theorem rangeSum_nonneg_of_last_nonneg (g : Nat → Int) (lo len : Nat)
    (hadj : ∀ j, lo ≤ j → j + 1 < lo + len → 0 ≤ g j + g (j + 1))
    (hlast : 0 < len → 0 ≤ g (lo + len - 1)) :
    0 ≤ rangeSum g lo len := by
  by_cases hpar : len % 2 = 0
  · have hm : len = 2 * (len / 2) := by omega
    rw [hm]
    exact rangeSum_even_nonneg g lo (len / 2) (fun j hj1 hj2 => hadj j hj1 (by omega))
  · have hm : len = 2 * (len / 2) + 1 := by omega
    have h0 : 0 ≤ g (lo + len - 1) := hlast (by omega)
    have hidx : lo + 2 * (len / 2) = lo + len - 1 := by omega
    rw [hm]
    have hge := rangeSum_odd_ge_last g lo (len / 2) (fun j hj1 hj2 => hadj j hj1 (by omega))
    rw [hidx] at hge
    omega

/-- Universal `-1` lower bound for any vertical run when `g j >= -1` and `g j + g (j+1) >= 0`. -/
theorem rangeSum_ge_neg_one (g : Nat → Int) (lo len : Nat)
    (hlb : ∀ j, lo ≤ j → j < lo + len → -1 ≤ g j)
    (hadj : ∀ j, lo ≤ j → j + 1 < lo + len → 0 ≤ g j + g (j + 1)) :
    -1 ≤ rangeSum g lo len := by
  by_cases hpar : len % 2 = 0
  · have hm : len = 2 * (len / 2) := by omega
    rw [hm]
    have h0 := rangeSum_even_nonneg g lo (len / 2) (fun j hj1 hj2 => hadj j hj1 (by omega))
    omega
  · have hm : len = 2 * (len / 2) + 1 := by omega
    have hfirst : -1 ≤ g lo := hlb lo (Nat.le_refl lo) (by omega)
    rw [hm]
    have hge := rangeSum_odd_ge_first g lo (len / 2) (fun j hj1 hj2 => hadj j hj1 (by omega))
    omega

/-- Bottom tail inequality `2 * sum_{j = j1}^{y1 - 1} g j + g y1 >= 0` for the first dropout `y1`. -/
theorem bot_tail_nonneg (g : Nat → Int) (j1 y1 : Nat) (hle : j1 ≤ y1)
    (hlb : ∀ j, j1 ≤ j → j < y1 → -1 ≤ g j)
    (hadj : ∀ j, j1 ≤ j → j + 1 < y1 → 0 ≤ g j + g (j + 1))
    (hy1_nonneg : 0 ≤ g y1)
    (hy1_up : j1 < y1 → g (y1 - 1) < 0 → 2 ≤ g y1) :
    0 ≤ 2 * rangeSum g j1 (y1 - j1) + g y1 := by
  by_cases hlt : j1 < y1
  · by_cases hneg : g (y1 - 1) < 0
    · have h2 : 2 ≤ g y1 := hy1_up hlt hneg
      have hge := rangeSum_ge_neg_one g j1 (y1 - j1)
        (fun j hj1 hj2 => hlb j hj1 (by omega))
        (fun j hj1 hj2 => hadj j hj1 (by omega))
      omega
    · have hidx : j1 + (y1 - j1) - 1 = y1 - 1 := by omega
      have h0 := rangeSum_nonneg_of_last_nonneg g j1 (y1 - j1)
        (fun j hj1 hj2 => hadj j hj1 (by omega))
        (fun _ => by rw [hidx]; omega)
      omega
  · have heq : y1 - j1 = 0 := by omega
    rw [heq, rangeSum_zero]
    omega

/-- Top tail inequality `g yq + 2 * sum_{j = yq + 1}^{j2} g j >= 0` after the last dropout `yq`. -/
theorem top_tail_nonneg (g : Nat → Int) (yq j2 : Nat) (hle : yq ≤ j2)
    (hlb : ∀ j, yq < j → j ≤ j2 → -1 ≤ g j)
    (hadj : ∀ j, yq < j → j + 1 ≤ j2 → 0 ≤ g j + g (j + 1))
    (hyq_nonneg : 0 ≤ g yq)
    (hyq_up : yq < j2 → g (yq + 1) < 0 → 2 ≤ g yq) :
    0 ≤ g yq + 2 * rangeSum g (yq + 1) (j2 - yq) := by
  by_cases hlt : yq < j2
  · by_cases hneg : g (yq + 1) < 0
    · have h2 : 2 ≤ g yq := hyq_up hlt hneg
      have hge := rangeSum_ge_neg_one g (yq + 1) (j2 - yq)
        (fun j hj1 hj2 => hlb j (by omega) (by omega))
        (fun j hj1 hj2 => hadj j (by omega) (by omega))
      omega
    · have h0 := rangeSum_nonneg_of_first_nonneg g (yq + 1) (j2 - yq)
        (fun j hj1 hj2 => hadj j (by omega) (by omega))
        (fun _ => by omega)
      omega
  · have heq : j2 - yq = 0 := by omega
    rw [heq, rangeSum_zero]
    omega

/-- Key half-endpoint dropout-span inequality: between any two consecutive isolated dropouts
    `y1 < y2` (`y1 + 2 <= y2`), `g y1 + 2 * sum_{j = y1+1}^{y2-1} g j + g y2 >= 2`. -/
theorem dropout_span_ge_two (g : Nat → Int) (y1 y2 : Nat) (hsep : y1 + 2 ≤ y2)
    (hlb : ∀ j, y1 < j → j < y2 → -1 ≤ g j)
    (hadj : ∀ j, y1 < j → j + 1 < y2 → 0 ≤ g j + g (j + 1))
    (heven1 : g y1 = 0 ∨ 2 ≤ g y1)
    (heven2 : g y2 = 0 ∨ 2 ≤ g y2)
    (hup1 : g (y1 + 1) < 0 → 2 ≤ g y1)
    (hup2 : g (y2 - 1) < 0 → 2 ≤ g y2)
    (hpeak : g y1 = 0 → g y2 = 0 → ∃ ys, y1 < ys ∧ ys < y2 ∧ 1 ≤ g ys) :
    2 ≤ g y1 + 2 * rangeSum g (y1 + 1) (y2 - y1 - 1) + g y2 := by
  rcases heven1 with hz1 | hge1
  · rcases heven2 with hz2 | hge2
    · obtain ⟨ys, hlo, hhi, hpos⟩ := hpeak hz1 hz2
      have h1pos : 0 ≤ g (y1 + 1) := by
        by_cases hneg : g (y1 + 1) < 0
        · have := hup1 hneg; omega
        · omega
      have h2pos : 0 ≤ g (y2 - 1) := by
        by_cases hneg : g (y2 - 1) < 0
        · have := hup2 hneg; omega
        · omega
      have hsplit1 : y2 - y1 - 1 = (ys - (y1 + 1)) + (1 + (y2 - 1 - ys)) := by omega
      have hbase1 : (y1 + 1) + (ys - (y1 + 1)) = ys := by omega
      rw [hsplit1, rangeSum_append, hbase1, rangeSum_append g ys 1 (y2 - 1 - ys), rangeSum_one]
      have hl : 0 ≤ rangeSum g (y1 + 1) (ys - (y1 + 1)) :=
        rangeSum_nonneg_of_first_nonneg g (y1 + 1) (ys - (y1 + 1))
          (fun j hj1 hj2 => hadj j (by omega) (by omega))
          (fun _ => h1pos)
      have hidx2 : (ys + 1) + (y2 - 1 - ys) - 1 = y2 - 1 := by omega
      have hr : 0 ≤ rangeSum g (ys + 1) (y2 - 1 - ys) :=
        rangeSum_nonneg_of_last_nonneg g (ys + 1) (y2 - 1 - ys)
          (fun j hj1 hj2 => hadj j (by omega) (by omega))
          (fun _ => by rw [hidx2]; exact h2pos)
      omega
    · have h1pos : 0 ≤ g (y1 + 1) := by
        by_cases hneg : g (y1 + 1) < 0
        · have := hup1 hneg; omega
        · omega
      have hmid : 0 ≤ rangeSum g (y1 + 1) (y2 - y1 - 1) :=
        rangeSum_nonneg_of_first_nonneg g (y1 + 1) (y2 - y1 - 1)
          (fun j hj1 hj2 => hadj j (by omega) (by omega))
          (fun _ => h1pos)
      omega
  · rcases heven2 with hz2 | hge2
    · have h2pos : 0 ≤ g (y2 - 1) := by
        by_cases hneg : g (y2 - 1) < 0
        · have := hup2 hneg; omega
        · omega
      have hidx2 : (y1 + 1) + (y2 - y1 - 1) - 1 = y2 - 1 := by omega
      have hmid : 0 ≤ rangeSum g (y1 + 1) (y2 - y1 - 1) :=
        rangeSum_nonneg_of_last_nonneg g (y1 + 1) (y2 - y1 - 1)
          (fun j hj1 hj2 => hadj j (by omega) (by omega))
          (fun _ => by rw [hidx2]; exact h2pos)
      omega
    · have hmid : -1 ≤ rangeSum g (y1 + 1) (y2 - y1 - 1) :=
        rangeSum_ge_neg_one g (y1 + 1) (y2 - y1 - 1)
          (fun j hj1 hj2 => hlb j (by omega) (by omega))
          (fun j hj1 hj2 => hadj j (by omega) (by omega))
      omega

/-- Total last-element helper on `y0 :: rest`. -/
def lastElem (y0 : Nat) : List Nat → Nat
  | [] => y0
  | y1 :: rest => lastElem y1 rest

/-- Inductive telescoping over `k + 1` separated dropout rows `y0 :: rest`:
    `2 * sum_{j = y0}^{ylast} g j - g y0 - g ylast >= 2 * rest.length` whenever adjacent spans score >= 2. -/
def SpanChainValid (g : Nat → Int) (y0 : Nat) : List Nat → Prop
  | [] => True
  | y1 :: rest =>
      y0 + 2 ≤ y1 ∧
      2 ≤ g y0 + 2 * rangeSum g (y0 + 1) (y1 - y0 - 1) + g y1 ∧
      SpanChainValid g y1 rest

theorem lastElem_ge_head (g : Nat → Int) :
    ∀ (y0 : Nat) (rest : List Nat), SpanChainValid g y0 rest → y0 ≤ lastElem y0 rest
  | y0, [], _ => Nat.le_refl y0
  | y0, y1 :: rest, ⟨hsep, _, hrest⟩ => by
      have ih := lastElem_ge_head g y1 rest hrest
      simp only [lastElem]
      omega

theorem spanChain_sum_bound (g : Nat → Int) :
    ∀ (y0 : Nat) (rest : List Nat),
      SpanChainValid g y0 rest →
      2 * (rest.length : Int) ≤
        2 * rangeSum g y0 (lastElem y0 rest - y0 + 1) - g y0 - g (lastElem y0 rest)
  | y0, [], _ => by
      have hlen : lastElem y0 [] - y0 + 1 = 1 := by simp [lastElem]
      rw [hlen, rangeSum_one]
      simp [lastElem]
      omega
  | y0, y1 :: rest, ⟨hsep, hspan, hrest⟩ => by
      have ih := spanChain_sum_bound g y1 rest hrest
      have hle_last : y1 ≤ lastElem y1 rest := lastElem_ge_head g y1 rest hrest
      simp only [lastElem, List.length_cons]
      have hdecomp : lastElem y1 rest - y0 + 1 =
          1 + ((y1 - y0 - 1) + (lastElem y1 rest - y1 + 1)) := by omega
      have hb1 : y0 + 1 + (y1 - y0 - 1) = y1 := by omega
      rw [hdecomp, rangeSum_append, rangeSum_one, rangeSum_append g (y0 + 1) (y1 - y0 - 1), hb1]
      omega

/-- Complete defect-column potential-step inequality for `q = (y0 :: rest).length >= 1` dropouts
    when `j2 <= s - 2` (so the column itself adds `+1` to `N_R`):
    `sum_{j = j1}^{j2} g j + 1 - q >= 0`. -/
theorem defect_col_step_interior (g : Nat → Int) (j1 j2 y0 : Nat) (rest : List Nat)
    (hj1 : j1 ≤ y0)
    (hvalid : SpanChainValid g y0 rest)
    (hj2 : lastElem y0 rest ≤ j2)
    (hbot : 0 ≤ 2 * rangeSum g j1 (y0 - j1) + g y0)
    (htop : 0 ≤ g (lastElem y0 rest) +
                2 * rangeSum g (lastElem y0 rest + 1) (j2 - lastElem y0 rest)) :
    0 ≤ rangeSum g j1 (j2 - j1 + 1) + 1 - ((y0 :: rest).length : Int) := by
  have hmid := spanChain_sum_bound g y0 rest hvalid
  have hle_y : y0 ≤ lastElem y0 rest := lastElem_ge_head g y0 rest hvalid
  have hsplit : j2 - j1 + 1 =
      (y0 - j1) + ((lastElem y0 rest - y0 + 1) + (j2 - lastElem y0 rest)) := by omega
  have hb1 : j1 + (y0 - j1) = y0 := by omega
  have hb2 : y0 + (lastElem y0 rest - y0 + 1) = lastElem y0 rest + 1 := by omega
  rw [hsplit, rangeSum_append, hb1, rangeSum_append g y0 (lastElem y0 rest - y0 + 1), hb2]
  simp only [List.length_cons]
  omega

/-- Complete defect-column potential-step inequality when `j2 = s - 1` (so the column adds `0`
    to `N_R`, and `s - 1` acts as an additional `(q + 1)`-st dropout `lastElem y0 rest = s - 1`
    with `g(s - 1) >= 0`): `sum_{j = j1}^{s - 1} g j - q >= 0`. -/
theorem defect_col_step_top_boundary (g : Nat → Int) (j1 y0 : Nat) (rest : List Nat)
    (hj1 : j1 ≤ y0)
    (hvalid : SpanChainValid g y0 rest)
    (hbot : 0 ≤ 2 * rangeSum g j1 (y0 - j1) + g y0)
    (hlast_nonneg : 0 ≤ g (lastElem y0 rest)) :
    0 ≤ rangeSum g j1 (lastElem y0 rest - j1 + 1) - (rest.length : Int) := by
  have hmid := spanChain_sum_bound g y0 rest hvalid
  have hle_y : y0 ≤ lastElem y0 rest := lastElem_ge_head g y0 rest hvalid
  have hsplit : lastElem y0 rest - j1 + 1 =
      (y0 - j1) + (lastElem y0 rest - y0 + 1) := by omega
  have hb1 : j1 + (y0 - j1) = y0 := by omega
  rw [hsplit, rangeSum_append, hb1]
  omega

/-- General telescoping lemma for potential-step bounds over `K` columns:
    if `colSum m + pot (m + 1) - pot m >= 0` for all `0 <= m < K` and `pot 0 = 0`, `pot K = 0`,
    then `rangeSum colSum 0 K >= 0`. -/
theorem potential_telescope_nonneg (colSum pot : Nat → Int) (K : Nat)
    (h0 : pot 0 = 0) (hK : pot K = 0)
    (hstep : ∀ m, m < K → 0 ≤ colSum m + pot (m + 1) - pot m) :
    0 ≤ rangeSum colSum 0 K := by
  suffices hgen : ∀ lo len, lo + len ≤ K → pot lo - pot (lo + len) ≤ rangeSum colSum lo len by
    have := hgen 0 K (by omega)
    simp [h0, hK] at this
    exact this
  intro lo len hle
  induction len generalizing lo with
  | zero =>
    simp [rangeSum]
  | succ len ih =>
    have hs := hstep lo (by omega)
    have hrec := ih (lo + 1) (by omega)
    have hshift : lo + 1 + len = lo + (len + 1) := by omega
    rw [hshift] at hrec
    simp only [rangeSum]
    omega

/-! ### Part 2: Algebraic Order & Witness Lemmas for Equal-Length Single-Arch Profiles -/

/-- Even-level central domination for monotone difference `phi_j <= phi_m` (`j < m`):
    if `a_i + a_j < 2 * a_m` and `b_j - a_j <= b_m - a_m`, then `a_i + b_j < a_m + b_m`. -/
theorem monotone_diff_even_dom (ai aj am bj bm : Int)
    (hchord : ai + aj < 2 * am) (hmono : bj - aj ≤ bm - am) :
    ai + bj < am + bm := by
  omega

/-- Odd-level central domination for monotone difference `phi_j <= phi_m <= phi_{m+1}` (`j <= m`):
    `a_i + b_j` lies strictly below BOTH `a_{m+1} + b_m` and `a_m + b_{m+1}`, and when
    `phi_m < phi_{m+1}` we additionally have `a_{m+1} + b_m < a_m + b_{m+1}`. -/
theorem monotone_diff_odd_dom (ai aj am amp1 bj bm bmp1 : Int)
    (hchord : ai + aj < am + amp1)
    (hmono1 : bj - aj ≤ bm - am)
    (hmono2 : bm - am ≤ bmp1 - amp1) :
    ai + bj < amp1 + bm ∧ amp1 + bm ≤ am + bmp1 ∧ ai + bj < am + bmp1 := by
  refine ⟨by omega, by omega, by omega⟩

/-- Strict ordering of nested chords at the same midpoint under monotone difference:
    if `a_{i2} + a_{j2} < a_{i1} + a_{j1}` and `b_{j2} - a_{j2} <= b_{j1} - a_{j1}`,
    then `a_{i2} + b_{j2} < a_{i1} + b_{j1}`. -/
theorem monotone_diff_nested_order (ai1 aj1 bj1 ai2 aj2 bj2 : Int)
    (hnest : ai2 + aj2 < ai1 + aj1) (hmono : bj2 - aj2 ≤ bj1 - aj1) :
    ai2 + bj2 < ai1 + bj1 := by
  omega

/-- Pure-positivity `N = 3` contradiction: `a1, b2 > 0` makes `a1 + b1 <= a2` and
    `a2 + b2 <= b1` simultaneously impossible. -/
theorem pure_pos_N3_contradiction (a1 a2 b1 b2 : Int)
    (ha1 : 0 < a1) (hb2 : 0 < b2)
    (hk2 : a1 + b1 ≤ a2) (hk4 : a2 + b2 ≤ b1) : False := by
  omega

/-- Pure-positivity `N = 4` central-diagonal extra witness: if `a1 + b1 <= a2` and
    `a3 + b3 <= b2` with `a1, a3, b1, b3 > 0`, then either `0 < a1 + b3 < a2 + b2`
    or `0 < a3 + b1 < a2 + b2`. -/
theorem pure_pos_N4_diag_witness (a1 a2 a3 b1 b2 b3 : Int)
    (ha1 : 0 < a1) (ha3 : 0 < a3)
    (hb1 : 0 < b1) (hb3 : 0 < b3)
    (hk2 : a1 + b1 ≤ a2) (hk6 : a3 + b3 ≤ b2) :
    (0 < a1 + b3 ∧ a1 + b3 < a2 + b2) ∨ (0 < a3 + b1 ∧ a3 + b1 < a2 + b2) := by
  by_cases h : a1 + b3 < a2 + b2
  · exact Or.inl ⟨by omega, h⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Pure-positivity `N = 4` odd-level contradiction on `gamma_-`: `a2, b2 > 0` makes
    `a2 + b1 <= a3` (from `less(2,1) = 0`) and `a3 + b2 <= b1` (from `less(3,2) = 0`) impossible. -/
theorem pure_pos_N4_odd_contradiction (a2 a3 b1 b2 : Int)
    (ha2 : 0 < a2) (hb2 : 0 < b2)
    (hk3 : a2 + b1 ≤ a3) (hk5 : a3 + b2 ≤ b1) : False := by
  omega

/-- Pure-positivity `N = 4` odd-level fallback on `gamma_+`: if `less(1,2) = 0` (`a1 + b2 <= b3`)
    and `less(2,3) = 0` (`a2 + b3 <= b1`) with `a2, b2 > 0`, then `a1 < b1` (certifying `less(0,1) >= 1`
    on `k = 1` via `(1,0)` vs `(0,1)`). -/
theorem pure_pos_N4_gamma_plus_witness (a1 a2 b1 b2 b3 : Int)
    (ha2 : 0 < a2) (hb2 : 0 < b2)
    (hk3 : a1 + b2 ≤ b3) (hk5 : a2 + b3 ≤ b1) : a1 < b1 := by
  omega

#print axioms dropout_span_ge_two
#print axioms defect_col_step_interior
#print axioms defect_col_step_top_boundary
#print axioms potential_telescope_nonneg
#print axioms monotone_diff_odd_dom
#print axioms pure_pos_N4_diag_witness
#print axioms pure_pos_N4_gamma_plus_witness

end PlanarIsolatedAndSingleArch
