/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import Mathlib

namespace RowBrunnMinkowski

/-- North/east paths from the origin, indexed by their endpoint. -/
inductive GridPath : ℕ → ℕ → Type where
  | origin : GridPath 0 0
  | east {r s} : GridPath r s → GridPath (r+1) s
  | north {r s} : GridPath r s → GridPath r (s+1)

namespace GridPath

/-- The column indices of the northward steps (latest step first). -/
def colVisits : {r s : ℕ} → GridPath r s → List ℕ
  | _, _, .origin => []
  | _, _, .east p => p.colVisits
  | _, _, @north r _ p => r :: p.colVisits

/-- The row indices of the eastward steps (latest step first). -/
def rowVisits : {r s : ℕ} → GridPath r s → List ℕ
  | _, _, .origin => []
  | _, _, @east _ s p => s :: p.rowVisits
  | _, _, .north p => p.rowVisits

theorem colVisits_le {r s} (p : GridPath r s) : ∀ i ∈ p.colVisits, i ≤ r := by
  induction p with
  | origin => simp [colVisits]
  | east p ih => exact fun i hi => Nat.le_succ_of_le (ih i hi)
  | north p ih => simpa [colVisits] using ih

theorem rowVisits_le {r s} (p : GridPath r s) : ∀ i ∈ p.rowVisits, i ≤ s := by
  induction p with
  | origin => simp [rowVisits]
  | north p ih => exact fun i hi => Nat.le_succ_of_le (ih i hi)
  | east p ih => simpa [rowVisits] using ih

/-- Path score, obtained by giving each step the average of its two endpoint weights. -/
noncomputable def score (u v : ℕ → ℝ) : {r s : ℕ} → GridPath r s → ℝ
  | _, _, .origin => 0
  | _, _, @east r s p => score u v p + ((u r + v s) + (u (r+1) + v s)) / 2
  | _, _, @north r s p => score u v p + ((u r + v s) + (u r + v (s+1))) / 2

end GridPath

/-- One-dimensional trapezoidal sum of row widths. -/
noncomputable def trap (u : ℕ → ℝ) (r : ℕ) : ℝ := ∑ i ∈ Finset.range r, (u i + u (i+1))/2

theorem path_score {r s} (p : GridPath r s) (u v : ℕ → ℝ) :
    p.score u v = trap u r + trap v s + (p.colVisits.map u).sum + (p.rowVisits.map v).sum := by
  induction p with
  | origin => simp [GridPath.score, GridPath.colVisits, GridPath.rowVisits, trap]
  | east p ih =>
    simp only [GridPath.score, GridPath.colVisits, GridPath.rowVisits, List.map_cons, List.sum_cons, ih]
    simp only [trap, Finset.sum_range_succ]
    ring
  | north p ih =>
    simp only [GridPath.score, GridPath.colVisits, GridPath.rowVisits, List.map_cons, List.sum_cons, ih]
    simp only [trap, Finset.sum_range_succ]
    ring

/-- An endpoint receives half the mass of an intermediate row. -/
noncomputable def weight (r i : ℕ) : ℝ := if i=0 ∨ i=r then 1/2 else 1

private theorem trap_offset (u : ℕ → ℝ) (r : ℕ) :
    trap u r = ∑ i ∈ Finset.range r, u i + (u r - u 0)/2 := by
  induction r with
  | zero => simp [trap]
  | succ r ih =>
    rw [trap, Finset.sum_range_succ, ← trap, ih, Finset.sum_range_succ]
    ring

theorem trap_eq_weight_sum (u : ℕ → ℝ) {r : ℕ} (hr : 0 < r) :
    trap u r = ∑ i ∈ Finset.range (r+1), weight r i * u i := by
  have h (i : ℕ) : weight r i * u i = u i - (if i=0 then u 0/2 else 0) -
       (if i=r then u r/2 else 0) := by
    by_cases hi : i=0
    · subst i
      simp [weight, (Nat.ne_of_gt hr).symm]
      ring
    by_cases hir : i=r
    · subst i
      simp [weight, hi]
      ring
    simp [weight,hi,hir]
  simp_rw [h]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ,
    Nat.lt_succ_self, if_true]
  rw [trap_offset, Finset.sum_range_succ]
  ring

private theorem sum_visits (l : List ℕ) (u : ℕ → ℝ) {r : ℕ} (bound : ∀ i ∈ l, i ≤ r) :
    (l.map u).sum = ∑ i ∈ Finset.range (r+1), (l.count i : ℝ)*u i := by
  classical
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset
  · exact fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (bound i (List.mem_toFinset.mp hi)))
  · intro i _ hm
    simp [List.count_eq_zero_of_not_mem (fun hi => hm (List.mem_toFinset.mpr hi))]

private theorem expected_visits {P : Type*} [Fintype P] (mass : P → ℝ)
    (visits : P → List ℕ) (u : ℕ → ℝ) {r : ℕ} (hr : 0<r) (k : ℝ)
    (ranges : ∀ p i, i ∈ visits p → i ≤ r)
    (marginal : ∀ i, i ≤ r → ∑ p, mass p * ((visits p).count i : ℝ) = k * weight r i) :
    ∑ p, mass p * ((visits p).map u).sum = k * trap u r := by
  classical
  simp_rw [fun p => sum_visits (visits p) u (ranges p), Finset.mul_sum]
  rw [Finset.sum_comm, trap_eq_weight_sum u hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = (∑ p, mass p * ((visits p).count i : ℝ)) * u i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = k * (weight r i * u i) := by rw [marginal i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]; ring

/-- A family of monotone paths with the stated pointwise crossing frequencies gives
the two trapezoidal row terms in the directional bound. -/
theorem row_bound_of_path_marginals {P : Type*} [Fintype P] {r s : ℕ}
    (hr : 0<r) (hs : 0<s) (path : P → GridPath r s) (mass : P → ℝ)
    (mass_nonneg : ∀ p, 0 ≤ mass p) (total : ∑ p, mass p = 1)
    (cols : ∀ i, i ≤ r → ∑ p, mass p * ((path p).colVisits.count i : ℝ) = (s:ℝ)/r * weight r i)
    (rows : ∀ j, j ≤ s → ∑ p, mass p * ((path p).rowVisits.count j : ℝ) = (r:ℝ)/s * weight s j)
    (u v : ℕ → ℝ) {b : ℝ} (observed : ∀ p, (path p).score u v ≤ b) :
    (1+(s:ℝ)/r)*trap u r + (1+(r:ℝ)/s)*trap v s ≤ b := by
  have c := expected_visits mass (fun p => (path p).colVisits) u hr ((s:ℝ)/r)
    (fun p => (path p).colVisits_le) cols
  have h := expected_visits mass (fun p => (path p).rowVisits) v hs ((r:ℝ)/s)
    (fun p => (path p).rowVisits_le) rows
  have upper : (∑ p, mass p * (path p).score u v) ≤ b := calc
    _ ≤ ∑ p, mass p * b := Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (observed p) (mass_nonneg p)
    _ = b := by rw [← Finset.sum_mul, total, one_mul]
  simp_rw [path_score, mul_add] at upper
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul, c, h] at upper
  linarith


end RowBrunnMinkowski

/-! Exact finite frequencies for interleaved grids of horizontal and vertical events. -/
namespace RowBrunnMinkowski
open Finset

/-- The horizontal index seen by a vertical event at `tick`. With `tie = 0`,
    a horizontal event at the same tick is already counted; with `tie = 1` it is not. -/
def horizontalState (r s h tick tie : ℕ) : ℕ :=
  ((range r).filter fun k => k*s + h + tie ≤ tick).card

/-- Count `f` on the horizontal states of the `s` vertical events for one path. -/
def visitSum (r s h v tie : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range s, f (horizontalState r s h (j*r+v) tie)

/-- Total over the `2rs` equally likely paths, leaving the vertical events unnormalized. -/
def eventSum (r s : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ h ∈ range s, ∑ v ∈ range r, ∑ tie ∈ range 2, visitSum r s h v tie f

/-- Number of vertical steps at horizontal state `i` on a specified path. -/
def visits (r s h v tie i : ℕ) : ℕ := visitSum r s h v tie (fun a => if a = i then 1 else 0)

/-- The horizontal events before a given tick form an initial segment. -/
theorem horizontalState_le_iff {r s h tick tie i : ℕ} (hi : i < r) :
    horizontalState r s h tick tie ≤ i ↔ tick < i*s + h + tie := by
  constructor
  · intro hsmall
    by_contra! hlarge
    have hsub : range (i+1) ⊆ (range r).filter (fun k => k*s + h + tie ≤ tick) := by
      intro k hk
      have hki : k ≤ i := by simpa only [mem_range, Nat.lt_succ_iff] using hk
      exact mem_filter.mpr ⟨mem_range.mpr (hki.trans_lt hi),
        le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right s hki) h) tie) hlarge⟩
    have hcard := Finset.card_le_card hsub
    rw [card_range] at hcard
    exact Nat.not_succ_le_self _ (hcard.trans hsmall)
  · intro hbefore
    have hsub : ((range r).filter fun k => k*s + h + tie ≤ tick) ⊆ range i := by
      intro k hk
      obtain ⟨_, hk⟩ := mem_filter.mp hk
      apply mem_range.mpr
      by_contra! hki
      have := Nat.mul_le_mul_right s hki
      omega
    exact (Finset.card_le_card hsub).trans_eq (card_range i)

private lemma grid_sum (r s : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range s, ∑ v ∈ range r, f (j*r+v)) = ∑ q ∈ range (s*r), f q := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private lemma count_below {L m : ℕ} (hm : m ≤ L) :
    (∑ t ∈ range L, if t < m then 1 else 0) = m := by
  rw [← Finset.sum_filter]
  have heq : (range L).filter (fun t => t < m) = range m := by
    ext t
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun ht => ht.trans_le hm
  simp [heq]

private lemma eventSum_by_ticks (r s : ℕ) (f : ℕ → ℕ) :
    eventSum r s f = ∑ h ∈ range s, ∑ tie ∈ range 2,
      ∑ q ∈ range (s*r), f (horizontalState r s h q tie) := by
  unfold eventSum visitSum
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro tie _
  rw [Finset.sum_comm]
  exact grid_sum r s (fun q => f (horizontalState r s h q tie))

/-- Exact cumulative event count up to any state before the right endpoint. -/
theorem eventSum_initial {r s i : ℕ} (hi : i < r) :
    eventSum r s (fun a => if a ≤ i then 1 else 0) = (2*i+1)*s^2 := by
  rw [eventSum_by_ticks]
  have hcut (h tie : ℕ) (hh : h < s) (ht : tie < 2) : i*s+h+tie ≤ s*r := by
    have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul, Nat.mul_comm r s] at this
    omega
  have sum_cut (h tie : ℕ) (hh : h < s) (ht : tie < 2) :
      (∑ q ∈ range (s*r), if horizontalState r s h q tie ≤ i then 1 else 0) = i*s+h+tie := by
    simpa only [horizontalState_le_iff hi] using count_below (hcut h tie hh ht)
  calc
    _ = ∑ h ∈ range s, (2*i*s+1 + (2*h)) := by
      apply Finset.sum_congr rfl
      intro h hh
      simp only [mem_range] at hh
      rw [show 2 = (1+1) by rfl, sum_range_succ, sum_range_one,
        sum_cut h 0 hh (by decide), sum_cut h 1 hh (by decide)]
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
      have hdouble := Finset.sum_range_id_mul_two s
      rw [mul_comm _ 2] at hdouble
      rw [← Finset.mul_sum (range s) (fun h : ℕ => h) 2, hdouble]
      cases s with
      | zero => simp
      | succ s => simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; ring

theorem horizontalState_le (r s h tick tie : ℕ) : horizontalState r s h tick tie ≤ r :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range r)

private theorem eventSum_all (r s : ℕ) :
    eventSum r s (fun a => if a ≤ r then 1 else 0) = 2*r*s^2 := by
  rw [eventSum_by_ticks]
  simp only [horizontalState_le, if_true, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
  ring

private theorem eventSum_add (r s : ℕ) (f g : ℕ → ℕ) :
    eventSum r s (fun a => f a + g a) = eventSum r s f + eventSum r s g := by
  simp only [eventSum, visitSum, sum_add_distrib]

private theorem eventSum_succ (r s i : ℕ) :
    eventSum r s (fun a => if a ≤ i then 1 else 0) + eventSum r s (fun a => if a = i+1 then 1 else 0)
      = eventSum r s (fun a => if a ≤ i+1 then 1 else 0) := by
  rw [← eventSum_add]
  congr 1
  funext a
  split_ifs <;> omega

/-- Among all vertical events on all `2*r*s` paths, each interior horizontal state is
    seen `2*s²` times, and the leftmost and rightmost state each occur `s²` times. -/
theorem visits_frequency {r s i : ℕ} (hr : 0 < r) (hi : i ≤ r) :
    (∑ h ∈ range s, ∑ v ∈ range r, ∑ tie ∈ range 2, visits r s h v tie i) =
      if i = 0 ∨ i = r then s^2 else 2*s^2 := by
  change eventSum r s (fun a => if a = i then 1 else 0) = _
  cases i with
  | zero => simpa using (eventSum_initial (s := s) hr)
  | succ i =>
    have hold := eventSum_initial (s := s) (i := i) (by omega : i < r)
    have hsplit := eventSum_succ r s i
    rw [hold] at hsplit
    by_cases he : i+1 = r
    · subst r
      rw [eventSum_all] at hsplit
      have hconst : 2*(i+1)*s^2 = (2*i+1)*s^2 + s^2 := by ring
      rw [hconst] at hsplit
      simpa using Nat.add_left_cancel hsplit
    · have hn : i+1 < r := by omega
      rw [eventSum_initial hn] at hsplit
      have hconst : (2*(i+1)+1)*s^2 = (2*i+1)*s^2 + 2*s^2 := by ring
      rw [hconst] at hsplit
      simpa [he] using Nat.add_left_cancel hsplit

end RowBrunnMinkowski

namespace RowBrunnMinkowski
open Finset

/-- Two offsets in their respective cells and one tie ordering. -/
abbrev Offset (r s : ℕ) := Fin s × Fin r × Fin 2

noncomputable def offsetMass (r s : ℕ) : ℝ := (2 * (r:ℝ) * s)⁻¹

private lemma sum_as_ranges (r s : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ p : Offset r s, f p.1 p.2.1 p.2.2) =
      ∑ h ∈ range s, ∑ v ∈ range r, ∑ tie ∈ range 2, f h v tie := by
  simp_rw [← Fin.sum_univ_eq_sum_range]
  simp only [Fintype.sum_prod_type]

private lemma sum_flip (f : ℕ → ℕ) : (∑ tie ∈ range 2, f (1-tie)) = ∑ tie ∈ range 2, f tie := by
  simp [Finset.sum_range_succ, add_comm]

theorem offsetMass_nonneg (r s : ℕ) : 0 ≤ offsetMass r s := by
  unfold offsetMass
  positivity

theorem offsetMass_total {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (∑ _p : Offset r s, offsetMass r s) = 1 := by
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, offsetMass]
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have hs' : (s:ℝ) ≠ 0 := by positivity
  field_simp

private lemma normalize_frequency {r s i k : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = if i=0 ∨ i=r then s^2 else 2*s^2) :
    offsetMass r s * (k : ℝ) = (s:ℝ)/r * weight r i := by
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have hs' : (s:ℝ) ≠ 0 := by positivity
  by_cases hi : i=0 ∨ i=r
  · simp only [hi, if_true] at hk
    rw [hk]
    simp only [offsetMass, weight, hi, if_true, Nat.cast_pow]
    field_simp
  · simp only [hi, if_false] at hk
    rw [hk]
    simp only [offsetMass, weight, hi, if_false, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_one]
    field_simp

/-- Normalized mean of the vertical visits to the horizontal state `i`. -/
theorem offset_col_mean {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (i : ℕ) (hi : i ≤ r) :
    (∑ p : Offset r s, offsetMass r s * (visits r s p.1 p.2.1 p.2.2 i : ℝ)) =
      (s:ℝ)/r * weight r i := by
  rw [← Finset.mul_sum, ← Nat.cast_sum]
  apply normalize_frequency hr hs
  rw [sum_as_ranges r s (fun h v tie => visits r s h v tie i)]
  exact visits_frequency hr hi

/-- Normalized mean of the horizontal visits to vertical state `j`. The complementary
    tie order describes the same scheduled path with the two axes exchanged. -/
theorem offset_row_mean {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (j : ℕ) (hj : j ≤ s) :
    (∑ p : Offset r s, offsetMass r s * (visits s r p.2.1 p.1 (1-p.2.2.val) j : ℝ)) =
      (r:ℝ)/s * weight s j := by
  rw [← Finset.mul_sum, ← Nat.cast_sum]
  have mass_swap : offsetMass r s = offsetMass s r := by unfold offsetMass; ring_nf
  rw [mass_swap]
  apply normalize_frequency hs hr
  rw [sum_as_ranges r s (fun h v tie => visits s r v h (1-tie) j), Finset.sum_comm]
  calc
    _ = ∑ v ∈ range r, ∑ h ∈ range s, ∑ tie ∈ range 2, visits s r v h tie j := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro h _
      exact sum_flip (fun k => visits s r v h k j)
    _ = _ := visits_frequency hs hj

end RowBrunnMinkowski

namespace RowBrunnMinkowski

open Finset

/-- Number of horizontal steps before the particular vertical step, for an interleaving order. -/
private noncomputable def beforeCount (R : ℕ → ℕ → Prop) (r j : ℕ) : ℕ := by
  classical exact ((range r).filter (fun i => R i j)).card

private noncomputable def crossCount (R : ℕ → ℕ → Prop) (r s i : ℕ) : ℕ :=
  ∑ j ∈ range s, if beforeCount R r j = i then 1 else 0

private abbrev reverseOrder (R : ℕ → ℕ → Prop) : ℕ → ℕ → Prop := fun j i => ¬R i j

private theorem cross_succ_right (R : ℕ → ℕ → Prop) (r s i : ℕ) :
    crossCount R r (s+1) i = crossCount R r s i + (if beforeCount R r s = i then 1 else 0) := by
  exact sum_range_succ _ _

private theorem cross_succ_left (R : ℕ → ℕ → Prop) (r s i : ℕ) (late : ∀ j<s, ¬R r j) :
    crossCount R (r+1) s i = crossCount R r s i := by
  classical
  apply sum_congr rfl
  intro j hj
  have hc : beforeCount R (r+1) j = beforeCount R r j := by
    simp [beforeCount, range_add_one, filter_insert, late j (mem_range.mp hj)]
  rw [hc]

private theorem beforeCount_all (R : ℕ → ℕ → Prop) (r j : ℕ) (early : ∀ i<r, R i j) :
    beforeCount R r j = r := by
  classical
  have hs : (range r).filter (fun i => R i j) = range r :=
    filter_eq_self.mpr (fun i hi => early i (mem_range.mp hi))
  simp only [beforeCount, hs, card_range]

private def Realizes (R : ℕ → ℕ → Prop) (r s : ℕ) : Prop :=
  ∃ p : GridPath r s, (∀ i, p.colVisits.count i = crossCount R r s i) ∧
    (∀ j, p.rowVisits.count j = crossCount (reverseOrder R) s r j)

private theorem append_east {R : ℕ → ℕ → Prop} {r s : ℕ}
    (late : ∀ j<s, ¬R r j) (prev : Realizes R r s) : Realizes R (r+1) s := by
  rcases prev with ⟨p,hc,hr⟩
  refine ⟨p.east,?_,?_⟩
  · intro i
    rw [cross_succ_left R r s i late]
    exact hc i
  · intro j
    rw [cross_succ_right, beforeCount_all (reverseOrder R) s r late]
    simp only [GridPath.rowVisits, List.count_cons, hr]
    by_cases e : s=j <;> simp [e]

private theorem append_north {R : ℕ → ℕ → Prop} {r s : ℕ}
    (late : ∀ i<r, R i s) (prev : Realizes R r s) : Realizes R r (s+1) := by
  rcases prev with ⟨p,hc,hr⟩
  refine ⟨p.north,?_,?_⟩
  · intro i
    rw [cross_succ_right, beforeCount_all R r s late]
    simp only [GridPath.colVisits, List.count_cons, hc]
    by_cases e : r=i <;> simp [e]
  · intro j
    rw [cross_succ_left (reverseOrder R) s r j (fun i hi neg => neg (late i hi))]
    exact hr j

/-- Merge two ordered collections, given the comparison relation for steps of opposite type. -/
private theorem realizes_of_order (R : ℕ → ℕ → Prop)
    (horizontal : ∀ {i i' j}, i ≤ i' → R i' j → R i j)
    (vertical : ∀ {i j j'}, j ≤ j' → R i j → R i j') (r s : ℕ) : Realizes R r s := by
  induction r generalizing s with
  | zero =>
    induction s with
    | zero =>
      exact ⟨.origin,by simp [GridPath.colVisits,crossCount],by simp [GridPath.rowVisits,crossCount]⟩
    | succ s ih => exact append_north (fun i hi => (Nat.not_lt_zero i hi).elim) ih
  | succ r ihr =>
    induction s with
    | zero => exact append_east (fun j hj => (Nat.not_lt_zero j hj).elim) (ihr 0)
    | succ s ihs =>
      by_cases h : R r s
      · exact append_north (fun i hi => horizontal (Nat.le_of_lt_succ hi) h) ihs
      · exact append_east (fun j hj hj' => h (vertical (Nat.le_of_lt_succ hj) hj')) (ihr (s+1))

private theorem visits_cross_eq (r s h v tie i : ℕ) :
    crossCount (fun k j => k*s+h+tie ≤ j*r+v) r s i = visits r s h v tie i := by
  classical
  unfold crossCount visits visitSum
  apply sum_congr rfl
  intro t _
  have eq : beforeCount (fun k j => k*s+h+tie ≤ j*r+v) r t =
      horizontalState r s h (t*r+v) tie := by
    unfold beforeCount horizontalState
    apply congrArg Finset.card
    ext k
    simp
  rw [eq]

/-- Each finite-grid offset/tie choice really does specify a single monotone path
with both required event counts simultaneously. -/
theorem exists_offset_path (r s h v tie : ℕ) (ht : tie<2) :
    ∃ p : GridPath r s,
      (∀ i, p.colVisits.count i = visits r s h v tie i) ∧
      (∀ j, p.rowVisits.count j = visits s r v h (1-tie) j) := by
  let R : ℕ → ℕ → Prop := fun k j => k*s+h+tie ≤ j*r+v
  obtain ⟨p,hc,hr⟩ := realizes_of_order R
    (fun {i i' j} e h => by dsimp [R] at *; have := Nat.mul_le_mul_right s e; omega)
    (fun {i j j'} e h => by dsimp [R] at *; have := Nat.mul_le_mul_right r e; omega) r s
  refine ⟨p,fun i => (hc i).trans (visits_cross_eq ..),?_⟩
  intro j
  rw [hr j]
  have hs : reverseOrder R = (fun l k => l*r+v+(1-tie) ≤ k*s+h) := by
    funext l k
    apply propext
    change (¬k*s+h+tie≤l*r+v) ↔ l*r+v+(1-tie)≤k*s+h
    omega
  rw [hs]
  exact visits_cross_eq .. 

end RowBrunnMinkowski

namespace RowBrunnMinkowski

/-- For every pair of real row profiles, one path already achieves their joint
trapezoidal bound, including the half weights on the two extreme rows. -/
theorem exists_path_score {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (u v : ℕ → ℝ) :
    ∃ p : GridPath r s, (1+(s:ℝ)/r)*trap u r + (1+(r:ℝ)/s)*trap v s ≤ p.score u v := by
  classical
  have existsP (o : Offset r s) := exists_offset_path r s o.1 o.2.1 o.2.2 o.2.2.isLt
  let path (o : Offset r s) := (existsP o).choose
  have hc (o : Offset r s) (i : ℕ) := (existsP o).choose_spec.1 i
  have hv (o : Offset r s) (j : ℕ) := (existsP o).choose_spec.2 j
  have cols (i : ℕ) (hi : i≤r) :
      (∑ o, offsetMass r s * ((path o).colVisits.count i : ℝ)) = (s:ℝ)/r * weight r i := by
    simp only [path, hc]
    exact offset_col_mean hr hs i hi
  have rows (j : ℕ) (hj : j ≤ s) :
      (∑ o, offsetMass r s * ((path o).rowVisits.count j : ℝ)) = (r:ℝ)/s * weight s j := by
    simp only [path, hv]
    exact offset_row_mean hr hs j hj
  have nempty : (Finset.univ : Finset (Offset r s)).Nonempty :=
    ⟨(⟨0,hs⟩,⟨0,hr⟩,0), Finset.mem_univ _⟩
  obtain ⟨o,_,largest⟩ := Finset.exists_max_image Finset.univ (fun o => (path o).score u v) nempty
  exact ⟨path o, row_bound_of_path_marginals hr hs path (fun _ => offsetMass r s)
    (fun _ => offsetMass_nonneg ..) (offsetMass_total hr hs) cols rows u v
    (fun p => largest p (Finset.mem_univ _))⟩

/-- Any quantity bounding every monotone-path score bounds this trapezoidal expression. -/
theorem row_bound_of_all_paths {r s : ℕ} (hr : 0<r) (hs : 0<s) (u v : ℕ → ℝ)
    {b : ℝ} (upper : ∀ p : GridPath r s, p.score u v ≤ b) :
    (1+(s:ℝ)/r)*trap u r + (1+(r:ℝ)/s)*trap v s ≤ b := by
  obtain ⟨p,hp⟩ := exists_path_score hr hs u v
  exact hp.trans (upper p)


end RowBrunnMinkowski

namespace RowBrunnMinkowski

/-- The exact slack in the weighted final step of the row bound. -/
theorem row_weighted_slack {a b r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 < r) (hs : 0 < s) :
    (1 + s/r)*a + (1 + r/s)*b - (√a + √b)^2 = (s*√a - r*√b)^2 / (r*s) := by
  calc
    _ = (1 + s/r)*(√a)^2 + (1 + r/s)*(√b)^2 - (√a + √b)^2 := by
      rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ = _ := by field_simp; ring

theorem row_sqrt_le {a b c r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 < r) (hs : 0 < s) (hrow : (1 + s/r)*a + (1 + r/s)*b ≤ c) : √a + √b ≤ √c := by
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ hrow
  have h := div_nonneg (sq_nonneg (s*√a - r*√b)) (mul_nonneg hr.le hs.le)
  rwa [← row_weighted_slack ha hb hr hs, sub_nonneg] at h

/-- Ordered one-dimensional row sums, valid for arbitrary real coordinates. -/
theorem horizontal_count (u v : Finset ℝ) (hu : u.Nonempty) (hv : v.Nonempty) :
    u.card + v.card - 1 ≤ (u.image₂ (· + ·) v).card := by
  classical
  exact cauchy_davenport_add_of_linearOrder_isCancelAdd hu hv

end RowBrunnMinkowski

#print axioms RowBrunnMinkowski.exists_path_score
#print axioms RowBrunnMinkowski.row_sqrt_le
