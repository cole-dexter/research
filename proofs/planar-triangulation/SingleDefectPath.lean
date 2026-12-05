/-
Authors: Cole Dexter and Gemini (Antigravity).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Companion formalization for notes/planar-triangulation/single-defect-and-slope-excess.md.
Self-contained in core Lean 4 (no external imports required).
-/

namespace PlanarEnvelopeSingleDefect

/-- Sum of an integer sequence `g` over `[lo, lo + len)`. -/
def rangeSum (g : Nat → Int) (lo : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => g lo + rangeSum g (lo + 1) len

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

theorem rangeSum_nonneg (g : Nat → Int) (lo len : Nat)
    (h : ∀ k, lo ≤ k → k < lo + len → 0 ≤ g k) :
    0 ≤ rangeSum g lo len := by
  induction len generalizing lo with
  | zero => simp [rangeSum]
  | succ len ih =>
    have h0 : 0 ≤ g lo := h lo (Nat.le_refl lo) (by omega)
    have hrest : 0 ≤ rangeSum g (lo + 1) len :=
      ih (lo + 1) (fun k hk1 hk2 => h k (by omega) (by omega))
    simp only [rangeSum]
    omega

/-- Pairing consecutive entries on an even-length run `[lo, lo + 2*m)`. -/
theorem rangeSum_even_of_adj_nonneg (g : Nat → Int) (lo m : Nat)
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

/-- An odd-length run `[lo, lo + 2*m + 1)` is bounded below by its first entry,
    and also bounded below by its last entry, whenever adjacent sums are nonnegative. -/
theorem rangeSum_odd_ge_first (g : Nat → Int) (lo m : Nat)
    (hadj : ∀ j, lo ≤ j → j + 1 < lo + (2 * m + 1) → 0 ≤ g j + g (j + 1)) :
    g lo ≤ rangeSum g lo (2 * m + 1) := by
  have htail : 0 ≤ rangeSum g (lo + 1) (2 * m) :=
    rangeSum_even_of_adj_nonneg g (lo + 1) m (fun j hj1 hj2 => hadj j (by omega) (by omega))
  have hsplit : 2 * m + 1 = 1 + 2 * m := by omega
  rw [hsplit, rangeSum_append, rangeSum_one]
  omega

theorem rangeSum_odd_ge_last (g : Nat → Int) (lo m : Nat)
    (hadj : ∀ j, lo ≤ j → j + 1 < lo + (2 * m + 1) → 0 ≤ g j + g (j + 1)) :
    g (lo + 2 * m) ≤ rangeSum g lo (2 * m + 1) := by
  have hinit : 0 ≤ rangeSum g lo (2 * m) :=
    rangeSum_even_of_adj_nonneg g lo m (fun j hj1 hj2 => hadj j hj1 (by omega))
  rw [rangeSum_append g lo (2 * m) 1, rangeSum_one]
  omega

/-- Global-minimum split lemma on a single defect column (`tau_1 < 0 < tau_2`):
    if an odd-length vertical run `[lo, lo + 2*m + 1)` contains an interior global-minimum
    contact `v` (`lo < v < lo + 2*m`) where `g (v - 1) >= 0`, `g v >= 0`, and `g (v + 1) >= 0`,
    then the entire odd run has nonnegative sum! -/
theorem rangeSum_odd_split_at_contact (g : Nat → Int) (lo m v : Nat)
    (hv_lo : lo < v) (hv_hi : v < lo + 2 * m)
    (hadj : ∀ j, lo ≤ j → j + 1 < lo + (2 * m + 1) → 0 ≤ g j + g (j + 1))
    (hprev : 0 ≤ g (v - 1)) (hmid : 0 ≤ g v) (hnext : 0 ≤ g (v + 1)) :
    0 ≤ rangeSum g lo (2 * m + 1) := by
  have hpar : (∃ p, v - lo = 2 * p ∧ lo + 2 * m - v = 2 * (m - p)) ∨
              (∃ p, v - lo = 2 * p + 1 ∧ lo + 2 * m - v = 2 * (m - 1 - p) + 1) := by
    let d := v - lo
    by_cases heven : d % 2 = 0
    · refine Or.inl ⟨d / 2, ?_, ?_⟩ <;> omega
    · refine Or.inr ⟨d / 2, ?_, ?_⟩ <;> omega
  rcases hpar with ⟨p, hleft_len, hright_len⟩ | ⟨p, hleft_len, hright_len⟩
  · have hdecomp : 2 * m + 1 = 2 * p + (1 + 2 * (m - p)) := by omega
    rw [hdecomp, rangeSum_append, rangeSum_append g (lo + 2 * p) 1 (2 * (m - p)), rangeSum_one]
    have hl : 0 ≤ rangeSum g lo (2 * p) :=
      rangeSum_even_of_adj_nonneg g lo p (fun j hj1 hj2 => hadj j hj1 (by omega))
    have hr : 0 ≤ rangeSum g (lo + 2 * p + 1) (2 * (m - p)) :=
      rangeSum_even_of_adj_nonneg g (lo + 2 * p + 1) (m - p)
        (fun j hj1 hj2 => hadj j (by omega) (by omega))
    have hv_eq : lo + 2 * p = v := by omega
    rw [hv_eq] at hr ⊢
    omega
  · have hdecomp : 2 * m + 1 = (2 * p + 1) + (1 + (2 * (m - 1 - p) + 1)) := by omega
    rw [hdecomp, rangeSum_append, rangeSum_append g (lo + (2 * p + 1)) 1 (2 * (m - 1 - p) + 1),
        rangeSum_one]
    have hl : g (lo + 2 * p) ≤ rangeSum g lo (2 * p + 1) :=
      rangeSum_odd_ge_last g lo p (fun j hj1 hj2 => hadj j hj1 (by omega))
    have hr : g (lo + (2 * p + 1) + 1) ≤ rangeSum g (lo + (2 * p + 1) + 1) (2 * (m - 1 - p) + 1) :=
      rangeSum_odd_ge_first g (lo + (2 * p + 1) + 1) (m - 1 - p)
        (fun j hj1 hj2 => hadj j (by omega) (by omega))
    have hv1 : lo + 2 * p = v - 1 := by omega
    have hv2 : lo + (2 * p + 1) = v := by omega
    rw [hv1] at hl
    rw [hv2] at hr ⊢
    omega

/-- Pointwise net gain formula: at any column with `dA = 0` and row with `dB = 1`,
    having at least one strictly smaller anti-diagonal sum (`1 <= less`) forces `1 <= G`
    regardless of whether `dC = 0` or `dC = 1`. -/
theorem gain_pos_of_less_pos (less dC : Int) (hless : 1 ≤ less) (hdC : 0 ≤ dC) :
    1 ≤ 2 * less + dC - 0 - 1 := by
  omega

/-- Suffix moat witness inequalities (Subcases A1 and A2 of Theorem 2). -/
theorem suffix_gap_at_least_two (t bj2 bvp : Int)
    (ht : 0 < t) (hmin : t + bj2 ≤ 0 + bvp) (hdrop : bvp < bj2) : False := by
  omega

theorem suffix_witness_far_col (ai_prev ai_star bvp bvp_minus1 : Int)
    (ha : ai_prev ≤ ai_star) (hb : bvp < bvp_minus1) :
    ai_prev + bvp < ai_star + bvp_minus1 := by
  omega

theorem suffix_witness_adj_col (ai0_minus1 ai0_plus1 bvp bvp_minus2 : Int)
    (ha0 : ai0_minus1 = 0) (ha1 : ai0_plus1 = 0) (hb : bvp < bvp_minus2) :
    ai0_minus1 + bvp < ai0_plus1 + bvp_minus2 := by
  omega

/-- Full pathwise sum assembly for Theorem 2: if `pre` (columns `< i0`), `col` (column `i0`),
    and `post` (columns `> i0`) satisfy `pre >= 0`, `post >= 0`, and either `col >= 0`
    or (`col >= -1` with a strict witness `pre >= 1` or `post >= 1`), then `pre + col + post >= 0`. -/
theorem single_defect_path_total_nonneg (pre col post : Int)
    (hpre : 0 ≤ pre) (hpost : 0 ≤ post)
    (hcases : 0 ≤ col ∨ (-1 ≤ col ∧ (1 ≤ pre ∨ 1 ≤ post))) :
    0 ≤ pre + col + post := by
  omega

/-- Strictly monotone chains in `{0, ..., m - 1} x {0, ..., n - 1}` have length at most `m + n - 1`
    (formalizing the Global Monotone-Path Contact Lemma `|p cap (J_A x J_B)| <= |J_A| + |J_B| - 1`). -/
def IsStrictMonoGridChain : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | (x1, y1) :: (x2, y2) :: rest =>
      x1 ≤ x2 ∧ y1 ≤ y2 ∧ x1 + y1 < x2 + y2 ∧ IsStrictMonoGridChain ((x2, y2) :: rest)

theorem chain_coord_sum_bound (pts : List (Nat × Nat)) (m n : Nat)
    (hmono : IsStrictMonoGridChain pts)
    (hbounds : ∀ p ∈ pts, p.1 < m ∧ p.2 < n) :
    pts.length ≤ m + n - 1 := by
  match pts with
  | [] => simp
  | [(x, y)] =>
    have ⟨hx, hy⟩ := hbounds (x, y) (List.mem_cons_self ..)
    simp only [List.length]
    omega
  | (x1, y1) :: (x2, y2) :: rest =>
    have step_growth :
        ∀ (u v : Nat) (tail : List (Nat × Nat)),
          IsStrictMonoGridChain ((u, v) :: tail) →
          (∀ p ∈ ((u, v) :: tail), p.1 < m ∧ p.2 < n) →
          u + v + tail.length ≤ (m - 1) + (n - 1) := by
      intro u v tail
      induction tail generalizing u v with
      | nil =>
        intro _ hb
        have ⟨hu, hv⟩ := hb (u, v) (List.mem_cons_self ..)
        simp only [List.length]
        omega
      | cons hd tl ih =>
        rcases hd with ⟨u2, v2⟩
        intro hm hb
        simp only [IsStrictMonoGridChain] at hm
        rcases hm with ⟨_, _, hlt, hm'⟩
        have hb' : ∀ p ∈ ((u2, v2) :: tl), p.1 < m ∧ p.2 < n :=
          fun p hp => hb p (List.mem_cons_of_mem _ hp)
        have ih_res := ih u2 v2 hm' hb'
        simp only [List.length_cons]
        omega
    have hmain := step_growth x1 y1 ((x2, y2) :: rest) hmono hbounds
    have ⟨hx1, hy1⟩ := hbounds (x1, y1) (List.mem_cons_self ..)
    simp only [List.length_cons] at hmain ⊢
    omega

#print axioms rangeSum_odd_split_at_contact
#print axioms single_defect_path_total_nonneg
#print axioms chain_coord_sum_bound

end PlanarEnvelopeSingleDefect
