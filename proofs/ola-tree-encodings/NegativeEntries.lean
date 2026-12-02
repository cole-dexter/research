/-
  NegativeEntries.lean — Exact expectation, ensemble laws, and tree-balance
  extremality of negative entries in OLA vectors (Richman, Zhang, and Matsen IV
  2026, Section 3 Question 1).

  Co-authors and owners: Cole Dexter and Gemini 4 Neon.
-/

import Basic

namespace OLA

/-! ### 1. Exact Combinatorial Sign Criterion at Each Clade-Splitter -/

theorem nodup_append_of_disjoint {α : Type} {l1 l2 : List α}
    (h1 : Nodup l1) (h2 : Nodup l2) (hd : ∀ x ∈ l1, x ∉ l2) : Nodup (l1 ++ l2) := by
  induction h1 with
  | nil => exact h2
  | @cons y ys hy_not _ ih =>
    refine Nodup.cons ?_ (ih (fun z hz => hd z (List.mem_cons_of_mem y hz)))
    intro hy_app
    simp only [List.append_eq, List.mem_append] at hy_app
    cases hy_app with
    | inl h_in1 => exact hy_not h_in1
    | inr h_in2 => exact hd y (List.mem_cons_self ..) h_in2

theorem restrict_nodup {p : Nat → Bool} {T T' : BTree}
    (h : T.restrict p = some T') (hn : Nodup T.leaves) : Nodup T'.leaves := by
  induction T generalizing T' with
  | leaf x =>
    simp only [BTree.restrict] at h
    split at h
    · injection h with h'; subst h'; exact hn
    · contradiction
  | node l r ihl ihr =>
    have hnl := nodup_append_left hn
    have hnr := nodup_append_right hn
    simp only [BTree.restrict] at h
    cases hl : l.restrict p <;> cases hr : r.restrict p <;> rw [hl, hr] at h
    · contradiction
    · injection h with h'; subst h'; exact ihr hr hnr
    · injection h with h'; subst h'; exact ihl hl hnl
    · injection h with h'; subst h'
      rename_i l' r'
      exact nodup_append_of_disjoint (ihl hl hnl) (ihr hr hnr) (fun x hxl hxr =>
        nodup_disjoint hn (restrict_leaves_subset hl x hxl).1
          (restrict_leaves_subset hr x hxr).1)

/-- An annotated tree has a strictly negative root label if and only if it is an
    internal binary node whose root clade-splitter is positive. -/
theorem annotate_label_neg_iff {T : BTree} :
    T.annotate.label < 0 ↔ ∃ l r, T = .node l r ∧ 0 < max l.cf r.cf := by
  cases T with
  | leaf x =>
    simp only [BTree.annotate, LTNode.label, Int.ofNat_eq_natCast]
    constructor
    · intro h; omega
    · rintro ⟨_, _, h, _⟩; cases h
  | node l r =>
    simp only [BTree.annotate, LTNode.label, Int.ofNat_eq_natCast]
    constructor
    · intro h; refine ⟨l, r, rfl, ?_⟩; omega
    · rintro ⟨l', r', heq, hpos⟩
      injection heq with hl hr
      subst hl; subst hr; omega

/-- Whenever `T = .node l r` has pairwise distinct leaves, `0 < max l.cf r.cf`. -/
theorem cs_pos_of_nodup {l r : BTree} (hn : Nodup (BTree.node l r).leaves) :
    0 < max l.cf r.cf := by
  have hneq : l.cf ≠ r.cf := by
    intro heq
    exact nodup_disjoint hn (cf_mem_leaves l) (heq ▸ cf_mem_leaves r)
  omega

/-- **Clade-Splitter Negative-Entry Criterion:** For any subtree `S = .node sl sr` of a
    duplicate-free tree `T`, the OLA entry `olaEntry T S.cs` is strictly negative if and
    only if restricting the founder-containing child of `S` to labels `≤ S.cs` retains an
    internal binary node (equivalently, the two smallest labels of `S` lie in the same child). -/
theorem olaEntry_neg_iff_same_child {S T sl sr : BTree}
    (hS : S = .node sl sr) (hsub : SubtreeOf S T) (hn : Nodup T.leaves) :
    olaEntry T S.cs < 0 ↔
      (sl.cf < sr.cf ∧ ∃ a b, sl.restrict (fun x => decide (x ≤ sr.cf)) = some (.node a b)) ∨
      (sr.cf < sl.cf ∧ ∃ a b, sr.restrict (fun x => decide (x ≤ sl.cf)) = some (.node a b)) := by
  rw [olaEntry_subtree_locality hS hsub hn]
  have hnS : Nodup S.leaves := subtree_nodup hsub hn
  subst hS
  have hnl := nodup_append_left hnS
  have hnr := nodup_append_right hnS
  have hdisj : sl.cf ≠ sr.cf := by
    intro heq
    exact nodup_disjoint hnS (cf_mem_leaves sl) (heq ▸ cf_mem_leaves sr)
  by_cases hlt : sl.cf < sr.cf
  · have hm : (BTree.node sl sr).cs = sr.cf := by simp [BTree.cs]; omega
    have hsl_le : sl.cf ≤ sr.cf := by omega
    obtain ⟨slm, hslm⟩ := restrict_le_isSome_of_cf_le hsl_le
    have hsrm : sr.restrict (fun x => decide (x ≤ sr.cf)) = some (.leaf sr.cf) :=
      restrict_le_cf_eq_leaf hnr rfl
    have hm_not_slm : slm ≠ .leaf sr.cf := by
      intro heq
      have ⟨hmem, _⟩ := restrict_leaves_subset hslm sr.cf (by simp [heq, BTree.leaves])
      exact nodup_disjoint hnS hmem (cf_mem_leaves sr)
    have hneq_l : (slm.annotate == .lleaf sr.cf) = false := by
      cases h : (slm.annotate == .lleaf sr.cf)
      · rfl
      · exact False.elim (hm_not_slm (annotate_eq_lleaf_iff.mp h))
    have hentry : olaEntry (.node sl sr) (BTree.node sl sr).cs = slm.annotate.label := by
      rw [hm]
      simp [olaEntry, BTree.restrict, hslm, hsrm, BTree.annotate, LTNode.siblingLabel, hneq_l]
    rw [hentry, annotate_label_neg_iff]
    constructor
    · rintro ⟨a, b, hnode, _⟩
      exact Or.inl ⟨hlt, a, b, hnode ▸ hslm⟩
    · rintro (⟨_, a, b, hres⟩ | ⟨hgt, _⟩)
      · rw [hslm] at hres
        injection hres with hnode
        subst hnode
        exact ⟨a, b, rfl, cs_pos_of_nodup (restrict_nodup hslm hnl)⟩
      · omega
  · have hgt : sr.cf < sl.cf := by omega
    have hm : (BTree.node sl sr).cs = sl.cf := by simp [BTree.cs]; omega
    have hsr_le : sr.cf ≤ sl.cf := by omega
    obtain ⟨srm, hsrm⟩ := restrict_le_isSome_of_cf_le hsr_le
    have hslm : sl.restrict (fun x => decide (x ≤ sl.cf)) = some (.leaf sl.cf) :=
      restrict_le_cf_eq_leaf hnl rfl
    have hentry : olaEntry (.node sl sr) (BTree.node sl sr).cs = srm.annotate.label := by
      rw [hm]
      simp [olaEntry, BTree.restrict, hslm, hsrm, BTree.annotate, LTNode.siblingLabel]
    rw [hentry, annotate_label_neg_iff]
    constructor
    · rintro ⟨a, b, hnode, _⟩
      exact Or.inr ⟨hgt, a, b, hnode ▸ hsrm⟩
    · rintro (⟨hlt', _⟩ | ⟨_, a, b, hres⟩)
      · omega
      · rw [hsrm] at hres
        injection hres with hnode
        subst hnode
        exact ⟨a, b, rfl, cs_pos_of_nodup (restrict_nodup hsrm hnr)⟩

/-- **Ordered-Pair Split Identity:** Out of all `(a + b) * (a + b - 1)` ordered pairs of
    distinct leaves in an internal clade of child sizes `(a, b)`, `a * (a - 1) + b * (b - 1)`
    lie in the same child subtree (producing a negative OLA entry) and `2 * a * b` lie in
    opposite child subtrees (producing a non-negative OLA entry). -/
theorem ordered_pair_split_identity (a b : Int) :
    (a * (a - 1) + b * (b - 1)) + 2 * a * b = (a + b) * (a + b - 1) := by
  grind

/-! ### 2. Exact Rational Arithmetic & Expected Negative-Entry Functional `muNeg` -/

/-- Exact rational numbers represented with positive denominator. -/
structure QRat where
  num : Int
  den : Int
  den_pos : 0 < den

def QRat.ofInt (z : Int) : QRat := ⟨z, 1, by omega⟩

def QRat.add (p q : QRat) : QRat :=
  ⟨p.num * q.den + q.num * p.den, p.den * q.den,
   Int.mul_pos p.den_pos q.den_pos⟩

def QRat.sub (p q : QRat) : QRat :=
  ⟨p.num * q.den - q.num * p.den, p.den * q.den,
   Int.mul_pos p.den_pos q.den_pos⟩

def QRat.mul (p q : QRat) : QRat :=
  ⟨p.num * q.num, p.den * q.den,
   Int.mul_pos p.den_pos q.den_pos⟩

def QRat.eqv (p q : QRat) : Prop := p.num * q.den = q.num * p.den
def QRat.le (p q : QRat) : Prop := p.num * q.den ≤ q.num * p.den
def QRat.lt (p q : QRat) : Prop := p.num * q.den < q.num * p.den

theorem QRat.le_refl (p : QRat) : p.le p := Int.le_refl _

theorem QRat.eqv_symm {p q : QRat} (h : p.eqv q) : q.eqv p := h.symm

theorem QRat.le_of_eqv {p q : QRat} (h : p.eqv q) : p.le q := by
  unfold QRat.le; rw [h]; exact Int.le_refl _

/-- Helper: positive scaling preserves `<` on `Int`. -/
theorem mul_lt_mul_right_pos {x y c : Int} (h : x < y) (hc : 0 < c) : x * c < y * c := by
  have hd : 0 < y - x := by omega
  have hp : 0 < (y - x) * c := Int.mul_pos hd hc
  have hexp : (y - x) * c = y * c - x * c := by grind
  omega

theorem mul_le_mul_right_pos {x y c : Int} (h : x ≤ y) (hc : 0 < c) : x * c ≤ y * c := by
  by_cases heq : x = y
  · subst heq; exact Int.le_refl _
  · have hlt : x < y := by omega
    exact Int.le_of_lt (mul_lt_mul_right_pos hlt hc)

theorem mul_pos_cancel_right {x y c : Int} (h : x * c < y * c) (hc : 0 < c) : x < y := by
  by_cases hge : y ≤ x
  · have := mul_le_mul_right_pos hge hc
    omega
  · omega

theorem mul_nonneg_cancel_right {x y c : Int} (h : x * c ≤ y * c) (hc : 0 < c) : x ≤ y := by
  by_cases hgt : y < x
  · have := mul_lt_mul_right_pos hgt hc
    omega
  · omega

theorem QRat.le_trans {p q r : QRat} (h1 : p.le q) (h2 : q.le r) : p.le r := by
  unfold QRat.le at *
  have i1 := mul_le_mul_right_pos h1 r.den_pos
  have i2 := mul_le_mul_right_pos h2 p.den_pos
  have e1 : p.num * q.den * r.den = p.num * r.den * q.den := by grind
  have e2 : q.num * r.den * p.den = q.num * p.den * r.den := by grind
  have e3 : r.num * q.den * p.den = r.num * p.den * q.den := by grind
  have h3 : p.num * r.den * q.den ≤ r.num * p.den * q.den := by omega
  exact mul_nonneg_cancel_right h3 q.den_pos

theorem QRat.lt_of_le_of_lt {p q r : QRat} (h1 : p.le q) (h2 : q.lt r) : p.lt r := by
  unfold QRat.le QRat.lt at *
  have i1 := mul_le_mul_right_pos h1 r.den_pos
  have i2 := mul_lt_mul_right_pos h2 p.den_pos
  have e1 : p.num * q.den * r.den = p.num * r.den * q.den := by grind
  have e2 : q.num * r.den * p.den = q.num * p.den * r.den := by grind
  have e3 : r.num * q.den * p.den = r.num * p.den * q.den := by grind
  have h3 : p.num * r.den * q.den < r.num * p.den * q.den := by omega
  exact mul_pos_cancel_right h3 q.den_pos

theorem QRat.lt_of_lt_of_le {p q r : QRat} (h1 : p.lt q) (h2 : q.le r) : p.lt r := by
  unfold QRat.lt QRat.le at *
  have i1 := mul_lt_mul_right_pos h1 r.den_pos
  have i2 := mul_le_mul_right_pos h2 p.den_pos
  have e1 : p.num * q.den * r.den = p.num * r.den * q.den := by grind
  have e2 : q.num * r.den * p.den = q.num * p.den * r.den := by grind
  have e3 : r.num * q.den * p.den = r.num * p.den * q.den := by grind
  have h3 : p.num * r.den * q.den < r.num * p.den * q.den := by omega
  exact mul_pos_cancel_right h3 q.den_pos

theorem QRat.add_le_add {p1 p2 q1 q2 : QRat} (h1 : p1.le p2) (h2 : q1.le q2) :
    (p1.add q1).le (p2.add q2) := by
  unfold QRat.le QRat.add at *
  dsimp only
  have i1 := mul_le_mul_right_pos h1 (Int.mul_pos q1.den_pos q2.den_pos)
  have i2 := mul_le_mul_right_pos h2 (Int.mul_pos p1.den_pos p2.den_pos)
  have eqL : (p1.num * q1.den + q1.num * p1.den) * (p2.den * q2.den) =
             p1.num * p2.den * (q1.den * q2.den) + q1.num * q2.den * (p1.den * p2.den) := by grind
  have eqR : (p2.num * q2.den + q2.num * p2.den) * (p1.den * q1.den) =
             p2.num * p1.den * (q1.den * q2.den) + q2.num * q1.den * (p1.den * p2.den) := by grind
  omega

theorem QRat.add_lt_add_of_lt_of_le {p1 p2 q1 q2 : QRat} (h1 : p1.lt p2) (h2 : q1.le q2) :
    (p1.add q1).lt (p2.add q2) := by
  unfold QRat.lt QRat.le QRat.add at *
  dsimp only
  have i1 := mul_lt_mul_right_pos h1 (Int.mul_pos q1.den_pos q2.den_pos)
  have i2 := mul_le_mul_right_pos h2 (Int.mul_pos p1.den_pos p2.den_pos)
  have eqL : (p1.num * q1.den + q1.num * p1.den) * (p2.den * q2.den) =
             p1.num * p2.den * (q1.den * q2.den) + q1.num * q2.den * (p1.den * p2.den) := by grind
  have eqR : (p2.num * q2.den + q2.num * p2.den) * (p1.den * q1.den) =
             p2.num * p1.den * (q1.den * q2.den) + q2.num * q1.den * (p1.den * p2.den) := by grind
  omega

/-- Local negative-entry probability `(a(a-1) + b(b-1)) / ((a+b)(a+b-1))` for child sizes `a, b ≥ 1`. -/
def nodeNegProb (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) : QRat :=
  ⟨(a : Int) * ((a : Int) - 1) + (b : Int) * ((b : Int) - 1),
   ((a : Int) + (b : Int)) * ((a : Int) + (b : Int) - 1), by
    exact Int.mul_pos (by omega) (by omega)⟩

/-- Local non-negative-entry probability `2ab / ((a+b)(a+b-1))` for child sizes `a, b ≥ 1`. -/
def nodePosProb (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) : QRat :=
  ⟨2 * (a : Int) * (b : Int),
   ((a : Int) + (b : Int)) * ((a : Int) + (b : Int) - 1), by
    exact Int.mul_pos (by omega) (by omega)⟩

/-- Exact expected number of negative OLA entries `μ^-(T)` under a uniform leaf permutation. -/
def muNeg : BTree → QRat
  | .leaf _ => QRat.ofInt 0
  | .node l r =>
    ((muNeg l).add (muNeg r)).add
      (nodeNegProb l.leafCount r.leafCount (leafCount_pos l) (leafCount_pos r))

/-- Complementary expected non-negative entry sum `Φ^+(T) = ∑ 2 a_u b_u / (s_u (s_u - 1))`. -/
def phiPos : BTree → QRat
  | .leaf _ => QRat.ofInt 0
  | .node l r =>
    ((phiPos l).add (phiPos r)).add
      (nodePosProb l.leafCount r.leafCount (leafCount_pos l) (leafCount_pos r))

/-- **Complementarity Identity:** `μ^-(T) + Φ^+(T) = n - 1` for every rooted binary tree `T`. -/
theorem muNeg_add_phiPos_eq (T : BTree) :
    ((muNeg T).add (phiPos T)).eqv (QRat.ofInt ((T.leafCount : Int) - 1)) := by
  induction T with
  | leaf _ =>
    simp [muNeg, phiPos, BTree.leafCount, QRat.add, QRat.ofInt, QRat.eqv]
  | node l r ihl ihr =>
    simp only [muNeg, phiPos, BTree.leafCount, QRat.eqv, QRat.add, QRat.ofInt,
               nodeNegProb, nodePosProb] at *
    grind

/-! ### 3. Caterpillar Strict Unique Maximizer Theorem (All `n ≥ 4`) -/

/-- Canonical right-comb caterpillar on `n` leaves (`n ≥ 1`). -/
def catTree : Nat → BTree
  | 0 => .leaf 0
  | 1 => .leaf 0
  | k + 2 => .node (catTree (k + 1)) (.leaf (k + 1))

theorem catTree_leafCount : ∀ n : Nat, 1 ≤ n → (catTree n).leafCount = n
  | 0, h => by omega
  | 1, _ => rfl
  | k + 2, _ => by
    simp only [catTree, BTree.leafCount]
    have := catTree_leafCount (k + 1) (by omega)
    omega

/-- Shape predicate characterizing caterpillars: every internal node has at least one leaf child. -/
def IsCaterpillar : BTree → Bool
  | .leaf _ => true
  | .node l r =>
    ((l.leafCount == 1) || (r.leafCount == 1)) && IsCaterpillar l && IsCaterpillar r

/-- Direct rational recurrence for `Φ^+(Cat_n) = ∑_{j=2}^n 2/j`. -/
def catPhi : Nat → QRat
  | 0 => QRat.ofInt 0
  | 1 => QRat.ofInt 0
  | k + 2 => (catPhi (k + 1)).add ⟨2, ((k + 2 : Nat) : Int), by omega⟩

theorem phiPos_catTree_eqv : ∀ n : Nat, 1 ≤ n → (phiPos (catTree n)).eqv (catPhi n)
  | 0, h => by omega
  | 1, _ => by simp [catTree, phiPos, catPhi, QRat.eqv]
  | k + 2, _ => by
    have ih := phiPos_catTree_eqv (k + 1) (by omega)
    have hlc := catTree_leafCount (k + 1) (by omega)
    simp only [catTree, phiPos, catPhi, QRat.eqv, QRat.add, QRat.ofInt, nodePosProb,
               hlc, BTree.leafCount] at ih ⊢
    grind

private theorem cat_inc_ident (ai bi : Int) :
    (2 * ((ai + (bi + 1)) * (ai + (bi + 1) - 1)) +
      2 * ai * (bi + 1) * (bi + 1)) *
      ((ai + bi + 1) * ((ai + bi) * (ai + bi - 1))) -
    (2 * ((ai + bi) * (ai + bi - 1)) +
      2 * ai * bi * (ai + bi + 1)) *
      ((bi + 1) * ((ai + (bi + 1)) * (ai + (bi + 1) - 1))) =
    2 * ai * (ai + bi) * (ai + bi + 1) *
      ((ai * ai - 1) + 3 * bi * (ai - 1)) := by
  grind

/-- **Telescoping Step Lemma for Caterpillar Splits:** Fix `a ≥ 2`. Define the split excess
    `Δ(a, b) = (catPhi a + catPhi b + nodePosProb a b) - catPhi (a + b)`.
    At `b = 1` we have `Δ(a, 1) = 0`, and for every `b ≥ 1`, stepping `b ↦ b + 1` increases
    `Δ(a, b)` by `2a((a^2 - 1) + 3b(a - 1)) / ((b+1)(a+b-1)(a+b)(a+b+1)) > 0`. -/
theorem catPhi_split_strict (a b : Nat) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    (b = 1 ∧ (catPhi (a + 1)).eqv (((catPhi a).add (catPhi 1)).add (nodePosProb a 1 (by omega) (by omega)))) ∨
    (2 ≤ b ∧ (catPhi (a + b)).lt (((catPhi a).add (catPhi b)).add (nodePosProb a b (by omega) (by omega)))) := by
  induction b with
  | zero => omega
  | succ b' ih =>
    cases b' with
    | zero =>
      left
      refine ⟨rfl, ?_⟩
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
      have hsum : a' + 2 + 1 = a' + 3 := by omega
      rw [hsum]
      simp only [catPhi, nodePosProb, QRat.eqv, QRat.add, QRat.ofInt]
      grind
    | succ b'' =>
      right
      refine ⟨by omega, ?_⟩
      have hb1 : 1 ≤ b'' + 1 := by omega
      have hprev : (catPhi (a + (b'' + 1))).le
          (((catPhi a).add (catPhi (b'' + 1))).add (nodePosProb a (b'' + 1) (by omega) hb1)) := by
        cases ih hb1 with
        | inl hbase =>
          have hb0 : b'' = 0 := by omega
          subst hb0
          exact QRat.le_of_eqv hbase.2
        | inr hstrict =>
          exact Int.le_of_lt hstrict.2
      let qL : QRat := ⟨2, ((a + (b'' + 1) + 1 : Nat) : Int), by omega⟩
      let qB : QRat := ⟨2, ((b'' + 1 + 1 : Nat) : Int), by omega⟩
      have hcatL : (catPhi (a + (b'' + 1 + 1))).eqv
          ((catPhi (a + (b'' + 1))).add qL) := by
        obtain ⟨k, hk⟩ : ∃ k, a + (b'' + 1 + 1) = k + 2 := ⟨a + b'', by omega⟩
        have hk1 : a + (b'' + 1) = k + 1 := by omega
        have hk2 : a + (b'' + 1) + 1 = k + 2 := by omega
        rw [hk, hk1]
        simp only [QRat.eqv, qL, hk2, catPhi, QRat.add]
      have hcatB : catPhi (b'' + 1 + 1) = (catPhi (b'' + 1)).add qB := rfl
      let incL := qL.add (nodePosProb a (b'' + 1) (by omega) hb1)
      let incR := qB.add (nodePosProb a (b'' + 1 + 1) (by omega) (by omega))
      have hinc : incL.lt incR := by
        simp only [incL, incR, qL, qB, QRat.lt, QRat.add, nodePosProb]
        have hcast1 : ((a + (b'' + 1) + 1 : Nat) : Int) = (a : Int) + ((b'' + 1 : Nat) : Int) + 1 := by omega
        have hcast2 : ((b'' + 1 + 1 : Nat) : Int) = ((b'' + 1 : Nat) : Int) + 1 := by omega
        rw [hcast1, hcast2]
        have hsp := cat_inc_ident (a : Int) ((b'' + 1 : Nat) : Int)
        have hpos1 : 0 < 2 * (a : Int) * ((a : Int) + ((b'' + 1 : Nat) : Int)) *
            ((a : Int) + ((b'' + 1 : Nat) : Int) + 1) :=
          Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
        have hpos2 : 0 < ((a : Int) * (a : Int) - 1) +
            3 * ((b'' + 1 : Nat) : Int) * ((a : Int) - 1) := by
          have : 4 ≤ (a : Int) * (a : Int) := by
            have hsq : 0 ≤ ((a : Int) - 2) * ((a : Int) + 2) := Int.mul_nonneg (by omega) (by omega)
            have hid : ((a : Int) - 2) * ((a : Int) + 2) = (a : Int) * (a : Int) - 4 := by grind
            omega
          have : 0 < 3 * ((b'' + 1 : Nat) : Int) * ((a : Int) - 1) := Int.mul_pos (by omega) (by omega)
          omega
        have hprod := Int.mul_pos hpos1 hpos2
        omega
      let baseR := (catPhi a).add (catPhi (b'' + 1))
      have h1 : ((catPhi (a + (b'' + 1))).add qL).le
          ((baseR.add (nodePosProb a (b'' + 1) (by omega) hb1)).add qL) :=
        QRat.add_le_add hprev (QRat.le_refl qL)
      have hassoc1 : ((baseR.add (nodePosProb a (b'' + 1) (by omega) hb1)).add qL).eqv
          (baseR.add incL) := by
        simp only [incL, qL, QRat.eqv, QRat.add]
        grind
      have hstep1 : (catPhi (a + (b'' + 1 + 1))).le (baseR.add incL) :=
        QRat.le_trans (QRat.le_of_eqv hcatL) (QRat.le_trans h1 (QRat.le_of_eqv hassoc1))
      have h2 : (incL.add baseR).lt (incR.add baseR) :=
        QRat.add_lt_add_of_lt_of_le hinc (QRat.le_refl baseR)
      have hcommL : (baseR.add incL).eqv (incL.add baseR) := by
        simp only [QRat.eqv, QRat.add]; grind
      have hassocR : (incR.add baseR).eqv
          (((catPhi a).add ((catPhi (b'' + 1)).add qB)).add
            (nodePosProb a (b'' + 1 + 1) (by omega) (by omega))) := by
        simp only [baseR, incR, qB, QRat.eqv, QRat.add]; grind
      have hstep2 : (baseR.add incL).lt
          (((catPhi a).add (catPhi (b'' + 1 + 1))).add
            (nodePosProb a (b'' + 1 + 1) (by omega) (by omega))) := by
        rw [hcatB]
        exact QRat.lt_of_le_of_lt (QRat.le_of_eqv hcommL)
          (QRat.lt_of_lt_of_le h2 (QRat.le_of_eqv hassocR))
      exact QRat.lt_of_le_of_lt hstep1 hstep2

theorem QRat.add_lt_add_of_le_of_lt {p1 p2 q1 q2 : QRat} (h1 : p1.le p2) (h2 : q1.lt q2) :
    (p1.add q1).lt (p2.add q2) := by
  unfold QRat.lt QRat.le QRat.add at *
  dsimp only
  have i1 := mul_le_mul_right_pos h1 (Int.mul_pos q1.den_pos q2.den_pos)
  have i2 := mul_lt_mul_right_pos h2 (Int.mul_pos p1.den_pos p2.den_pos)
  have eqL : (p1.num * q1.den + q1.num * p1.den) * (p2.den * q2.den) =
             p1.num * p2.den * (q1.den * q2.den) + q1.num * q2.den * (p1.den * p2.den) := by grind
  have eqR : (p2.num * q2.den + q2.num * p2.den) * (p1.den * q1.den) =
             p2.num * p1.den * (q1.den * q2.den) + q2.num * q1.den * (p1.den * p2.den) := by grind
  omega

/-- **Universal Caterpillar Bound on `Φ^+`:** For every rooted binary tree `T` on `n` leaves,
    `(catPhi n) ≤ Φ^+(T)`, with equality if and only if `IsCaterpillar T = true`. -/
theorem catPhi_le_phiPos (T : BTree) :
    (catPhi T.leafCount).le (phiPos T) ∧
    (IsCaterpillar T = false → (catPhi T.leafCount).lt (phiPos T)) := by
  induction T with
  | leaf _ =>
    simp only [BTree.leafCount, catPhi, phiPos, IsCaterpillar]
    exact ⟨QRat.le_refl _, fun h => by cases h⟩
  | node l r ihl ihr =>
    have ha1 : 1 ≤ l.leafCount := leafCount_pos l
    have hb1 : 1 ≤ r.leafCount := leafCount_pos r
    have ⟨hle_l, hlt_l⟩ := ihl
    have ⟨hle_r, hlt_r⟩ := ihr
    have hmono : (((catPhi l.leafCount).add (catPhi r.leafCount)).add
        (nodePosProb l.leafCount r.leafCount ha1 hb1)).le (phiPos (.node l r)) :=
      QRat.add_le_add (QRat.add_le_add hle_l hle_r) (QRat.le_refl _)
    by_cases ha_eq : l.leafCount = 1
    · have hl_cat : IsCaterpillar l = true := by
        cases l with
        | leaf _ => rfl
        | node l1 l2 =>
          have := leafCount_pos l1; have := leafCount_pos l2
          simp only [BTree.leafCount] at ha_eq; omega
      by_cases hb_eq : r.leafCount = 1
      · have hr_cat : IsCaterpillar r = true := by
          cases r with
          | leaf _ => rfl
          | node r1 r2 =>
            have := leafCount_pos r1; have := leafCount_pos r2
            simp only [BTree.leafCount] at hb_eq; omega
        have his_cat : IsCaterpillar (.node l r) = true := by
          simp [IsCaterpillar, ha_eq, hl_cat, hr_cat]
        have hbase : (catPhi (l.leafCount + r.leafCount)).le
            (((catPhi l.leafCount).add (catPhi r.leafCount)).add
              (nodePosProb l.leafCount r.leafCount ha1 hb1)) := by
          simp [ha_eq, hb_eq, catPhi, nodePosProb, QRat.le, QRat.add, QRat.ofInt]
        exact ⟨QRat.le_trans hbase hmono, fun hf => by rw [his_cat] at hf; cases hf⟩
      · have hb2 : 2 ≤ r.leafCount := by omega
        have hbase_eqv : (catPhi (l.leafCount + r.leafCount)).eqv
            (((catPhi l.leafCount).add (catPhi r.leafCount)).add
              (nodePosProb l.leafCount r.leafCount ha1 hb1)) := by
          obtain ⟨b', hb'⟩ : ∃ b', r.leafCount = b' + 2 := ⟨r.leafCount - 2, by omega⟩
          have hs : l.leafCount + r.leafCount = b' + 3 := by omega
          rw [hs]
          simp only [QRat.eqv, ha_eq, hb', catPhi, nodePosProb, QRat.add, QRat.ofInt]
          grind
        refine ⟨QRat.le_trans (QRat.le_of_eqv hbase_eqv) hmono, ?_⟩
        intro hnot
        have hr_not : IsCaterpillar r = false := by
          cases hrc : IsCaterpillar r
          · rfl
          · simp [IsCaterpillar, ha_eq, hl_cat, hrc] at hnot
        have hstrict_sum :
            (((catPhi l.leafCount).add (catPhi r.leafCount)).add
              (nodePosProb l.leafCount r.leafCount ha1 hb1)).lt (phiPos (.node l r)) :=
          QRat.add_lt_add_of_lt_of_le (QRat.add_lt_add_of_le_of_lt hle_l (hlt_r hr_not)) (QRat.le_refl _)
        exact QRat.lt_of_le_of_lt (QRat.le_of_eqv hbase_eqv) hstrict_sum
    · have ha2 : 2 ≤ l.leafCount := by omega
      by_cases hb_eq : r.leafCount = 1
      · have hr_cat : IsCaterpillar r = true := by
          cases r with
          | leaf _ => rfl
          | node r1 r2 =>
            have := leafCount_pos r1; have := leafCount_pos r2
            simp only [BTree.leafCount] at hb_eq; omega
        have hbase_eqv : (catPhi (l.leafCount + r.leafCount)).eqv
            (((catPhi l.leafCount).add (catPhi r.leafCount)).add
              (nodePosProb l.leafCount r.leafCount ha1 hb1)) := by
          cases catPhi_split_strict l.leafCount 1 ha2 (by omega) with
          | inl h =>
            have h1 := h.2
            simp only [QRat.eqv, hb_eq] at h1 ⊢
            exact h1
          | inr h => omega
        refine ⟨QRat.le_trans (QRat.le_of_eqv hbase_eqv) hmono, ?_⟩
        intro hnot
        have hl_not : IsCaterpillar l = false := by
          cases hlc : IsCaterpillar l
          · rfl
          · simp [IsCaterpillar, hb_eq, hr_cat, hlc] at hnot
        have hstrict_sum :
            (((catPhi l.leafCount).add (catPhi r.leafCount)).add
              (nodePosProb l.leafCount r.leafCount ha1 hb1)).lt (phiPos (.node l r)) :=
          QRat.add_lt_add_of_lt_of_le (QRat.add_lt_add_of_lt_of_le (hlt_l hl_not) hle_r) (QRat.le_refl _)
        exact QRat.lt_of_le_of_lt (QRat.le_of_eqv hbase_eqv) hstrict_sum
      · have hsplit : (catPhi (l.leafCount + r.leafCount)).lt
            (((catPhi l.leafCount).add (catPhi r.leafCount)).add
              (nodePosProb l.leafCount r.leafCount ha1 hb1)) := by
          cases catPhi_split_strict l.leafCount r.leafCount ha2 hb1 with
          | inl h => omega
          | inr h => exact h.2
        have hstrict := QRat.lt_of_lt_of_le hsplit hmono
        exact ⟨Int.le_of_lt hstrict, fun _ => hstrict⟩

/-- **Caterpillar Strict Unique Maximizer Theorem (`μ^-`):** For every rooted binary tree `T`
    with `n = T.leafCount` leaves, `μ^-(T) ≤ μ^-(catTree n)`, with strict inequality
    `μ^-(T) < μ^-(catTree n)` whenever `IsCaterpillar T = false`. -/
theorem muNeg_le_caterpillar (T : BTree) :
    (muNeg T).le (muNeg (catTree T.leafCount)) ∧
    (IsCaterpillar T = false → (muNeg T).lt (muNeg (catTree T.leafCount))) := by
  have hn1 : 1 ≤ T.leafCount := leafCount_pos T
  have hsumT := muNeg_add_phiPos_eq T
  have hsumC := muNeg_add_phiPos_eq (catTree T.leafCount)
  rw [catTree_leafCount T.leafCount hn1] at hsumC
  have hcat_eqv := phiPos_catTree_eqv T.leafCount hn1
  have ⟨hphi_le, hphi_lt⟩ := catPhi_le_phiPos T
  have hphi_cat_le : (phiPos (catTree T.leafCount)).le (phiPos T) :=
    QRat.le_trans (QRat.le_of_eqv hcat_eqv) hphi_le
  simp only [QRat.eqv, QRat.add, QRat.ofInt, QRat.le, QRat.lt] at hsumT hsumC hphi_cat_le ⊢
  have hdT := (muNeg T).den_pos
  have hdPT := (phiPos T).den_pos
  have hdC := (muNeg (catTree T.leafCount)).den_pos
  have hdPC := (phiPos (catTree T.leafCount)).den_pos
  constructor
  · apply mul_nonneg_cancel_right (c := (phiPos T).den * (phiPos (catTree T.leafCount)).den)
      ?_ (Int.mul_pos hdPT hdPC)
    have hid :
        (muNeg (catTree T.leafCount)).num * (muNeg T).den *
          ((phiPos T).den * (phiPos (catTree T.leafCount)).den) -
        (muNeg T).num * (muNeg (catTree T.leafCount)).den *
          ((phiPos T).den * (phiPos (catTree T.leafCount)).den) =
        ((phiPos T).num * (phiPos (catTree T.leafCount)).den -
          (phiPos (catTree T.leafCount)).num * (phiPos T).den) *
          ((muNeg T).den * (muNeg (catTree T.leafCount)).den) := by
      grind
    have hdiff_nonneg : 0 ≤ ((phiPos T).num * (phiPos (catTree T.leafCount)).den -
        (phiPos (catTree T.leafCount)).num * (phiPos T).den) *
        ((muNeg T).den * (muNeg (catTree T.leafCount)).den) :=
      Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos hdT hdC))
    omega
  · intro hnot
    have hphi_cat_lt : (phiPos (catTree T.leafCount)).lt (phiPos T) :=
      QRat.lt_of_le_of_lt (QRat.le_of_eqv hcat_eqv) (hphi_lt hnot)
    simp only [QRat.lt] at hphi_cat_lt
    apply mul_pos_cancel_right (c := (phiPos T).den * (phiPos (catTree T.leafCount)).den)
      ?_ (Int.mul_pos hdPT hdPC)
    have hid :
        (muNeg (catTree T.leafCount)).num * (muNeg T).den *
          ((phiPos T).den * (phiPos (catTree T.leafCount)).den) -
        (muNeg T).num * (muNeg (catTree T.leafCount)).den *
          ((phiPos T).den * (phiPos (catTree T.leafCount)).den) =
        ((phiPos T).num * (phiPos (catTree T.leafCount)).den -
          (phiPos (catTree T.leafCount)).num * (phiPos T).den) *
          ((muNeg T).den * (muNeg (catTree T.leafCount)).den) := by
      grind
    have hdiff_pos : 0 < ((phiPos T).num * (phiPos (catTree T.leafCount)).den -
        (phiPos (catTree T.leafCount)).num * (phiPos T).den) *
        ((muNeg T).den * (muNeg (catTree T.leafCount)).den) :=
      Int.mul_pos (by omega) (Int.mul_pos hdT hdC)
    omega

/-! ### 4. Yule–Harding Exact Linear Expectation Law `(n - 2) / 3` -/

/-- Sum `∑_{a=1}^{k} a * (n - a)` used in the Yule–Harding uniform split recurrence. -/
def splitProdSum (n : Int) : Nat → Int
  | 0 => 0
  | k + 1 => splitProdSum n k + (Int.ofNat (k + 1)) * (n - Int.ofNat (k + 1))

theorem six_mul_splitProdSum (n : Nat) :
    6 * splitProdSum (Int.ofNat n) (n - 1) =
      (Int.ofNat n - 1) * Int.ofNat n * (Int.ofNat n + 1) := by
  have hgen : ∀ (N : Int) (k : Nat),
      6 * splitProdSum N k =
        Int.ofNat k * (Int.ofNat k + 1) * (3 * N - 2 * Int.ofNat k - 1) := by
    intro N k
    induction k with
    | zero => simp [splitProdSum]
    | succ k ih =>
      simp only [splitProdSum]
      grind
  rw [hgen]
  cases n with
  | zero => simp
  | succ m =>
    have hm : m + 1 - 1 = m := by omega
    rw [hm]
    grind

/-- Exact Yule–Harding scaled expectation `3 * E_Y(n)`: `0` at `n ≤ 1`, `n - 2` for `n ≥ 2`. -/
def yuleMu3 (n : Nat) : Int :=
  if n ≤ 1 then 0 else Int.ofNat n - 2

theorem yuleMu3_of_gt_one {n : Nat} (h : 2 ≤ n) : yuleMu3 n = Int.ofNat n - 2 := by
  unfold yuleMu3
  split
  · omega
  · rfl

/-- Sum of `yuleMu3 a + yuleMu3 (n - a)` over `a = 1, ..., k`. -/
def yuleChildSum (n : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => yuleChildSum n k + yuleMu3 (k + 1) + yuleMu3 (n - (k + 1))

theorem yuleChildSum_eq (n : Nat) (hn : 2 ≤ n) :
    yuleChildSum n (n - 1) = (Int.ofNat n - 1) * (Int.ofNat n - 4) + 2 := by
  have hlin : ∀ k : Nat, k ≤ n - 1 →
      yuleChildSum n k =
        Int.ofNat k * (Int.ofNat n - 4) +
        (if 1 ≤ k then 1 else 0) +
        (if n - 1 ≤ k then 1 else 0) := by
    intro k hk
    induction k with
    | zero =>
      have : ¬ (n - 1 ≤ 0) := by omega
      simp [yuleChildSum, this]
    | succ m ih =>
      have hm : m ≤ n - 1 := by omega
      rw [yuleChildSum, ih hm]
      by_cases h1 : m = 0
      · subst h1
        simp only [Nat.zero_add]
        by_cases hn2 : n = 2
        · subst hn2; simp [yuleMu3]
        · have hnot : ¬ (n - 1 ≤ 1) := by omega
          have hy1 : yuleMu3 1 = 0 := rfl
          have hyn1 : yuleMu3 (n - 1) = Int.ofNat (n - 1) - 2 := yuleMu3_of_gt_one (by omega)
          rw [hy1, hyn1]
          simp only [Nat.le_refl, hnot, ite_true, ite_false]
          grind
      · have hm1 : 1 ≤ m := by omega
        have hm1' : 1 ≤ m + 1 := by omega
        by_cases hlast : m + 1 = n - 1
        · have hnot_prev : ¬ (n - 1 ≤ m) := by omega
          have hnow : n - 1 ≤ m + 1 := by omega
          have hsub : n - (m + 1) = 1 := by omega
          have hym : yuleMu3 (m + 1) = Int.ofNat (m + 1) - 2 := yuleMu3_of_gt_one (by omega)
          have hy1 : yuleMu3 1 = 0 := rfl
          rw [hsub, hym, hy1]
          simp only [hm1, hm1', hnot_prev, hnow, ite_true, ite_false]
          grind
        · have hnot_prev : ¬ (n - 1 ≤ m) := by omega
          have hnot_now : ¬ (n - 1 ≤ m + 1) := by omega
          have hym1 : yuleMu3 (m + 1) = Int.ofNat (m + 1) - 2 := yuleMu3_of_gt_one (by omega)
          have hym2 : yuleMu3 (n - (m + 1)) = Int.ofNat (n - (m + 1)) - 2 :=
            yuleMu3_of_gt_one (by omega)
          rw [hym1, hym2]
          simp only [hm1, hm1', hnot_prev, hnot_now, ite_true, ite_false]
          have hnat : Int.ofNat (n - (m + 1)) = Int.ofNat n - Int.ofNat (m + 1) := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [hnat]
          grind
  rw [hlin (n - 1) (Nat.le_refl _)]
  have h1 : 1 ≤ n - 1 := by omega
  have h2 : n - 1 ≤ n - 1 := Nat.le_refl _
  simp only [h1, h2, ite_true]
  have hnat : Int.ofNat (n - 1) = Int.ofNat n - 1 := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [hnat]
  grind

/-- **Yule–Harding `(n - 2) / 3` Recurrence Theorem:** Clearing `3 * n * (n - 1)^2` in
    `E_Y(n) = (1 / (n - 1)) * ∑_{a=1}^{n-1} (E_Y(a) + E_Y(n - a) + 1 - 2a(n-a)/(n(n-1)))`
    gives `n * (n - 1)^2 * (3 * E_Y(n)) = n * (n - 1)^2 * (n - 2)` identically for all `n ≥ 2`. -/
theorem yule_expectation_recurrence (n : Nat) (hn : 2 ≤ n) :
    Int.ofNat n * (Int.ofNat n - 1) * yuleChildSum n (n - 1) +
      3 * Int.ofNat n * (Int.ofNat n - 1) * (Int.ofNat n - 1) -
      6 * splitProdSum (Int.ofNat n) (n - 1) =
    Int.ofNat n * (Int.ofNat n - 1) * (Int.ofNat n - 1) * yuleMu3 n := by
  rw [yuleChildSum_eq n hn, six_mul_splitProdSum n, yuleMu3_of_gt_one hn]
  grind

/-! ### 5. Convex Lower Envelope & Fully Balanced (`FB_h`) Strict Minimizer Identities -/

/-- Exact numerator identity for the convex lower-envelope slope increment:
    `s_h - s_{h-1} = (M - 1)/(M(2M - 1)) - (M - 2)/(2M(M - 1)) = M / (2M(M - 1)(2M - 1))`
    `= 1 / (2(M - 1)(2M - 1)) > 0` for `M = 2^{h-1} ≥ 2`. -/
theorem slope_diff_ident (M : Int) :
    2 * (M - 1) * (M - 1) - (M - 2) * (2 * M - 1) = M := by
  grind

/-- **Convex Lower-Envelope High-Split Polynomial Identity (`b ≥ M`, `M < n ≤ 2M`):**
    Writing `t = 2M - n ≥ 0`, the cleared-denominator excess of `S_h(a) + S_h(b) + 1 - 2ab/(n(n-1))`
    above `S_h(n)` equals `M * t * (t - 1) + 2 * (2M - 1) * (M * (n - M) - a * (n - a)) ≥ 0`,
    and at `n = 2M` (`t = 0`) equals `2 * (2M - 1) * (M - a)^2`, which is strictly positive
    for every unbalanced split `a < M`! -/
theorem lower_envelope_step_hi (M n a : Int) (hM : 1 ≤ M) (hn_lo : M < n)
    (hn_hi : n ≤ 2 * M) (_ha_lo : 1 ≤ a) (hb_ge : M ≤ n - a) :
    let t := 2 * M - n
    0 ≤ M * n * (n - 1) - 2 * (2 * M - 1) * a * (n - a) ∧
    (M * n * (n - 1) - 2 * (2 * M - 1) * a * (n - a) =
      M * t * (t - 1) + 2 * (2 * M - 1) * ((M - a) * (n - M - a))) ∧
    (n = 2 * M → a < M → 0 < M * n * (n - 1) - 2 * (2 * M - 1) * a * (n - a)) := by
  dsimp only
  have hid : M * n * (n - 1) - 2 * (2 * M - 1) * a * (n - a) =
      M * (2 * M - n) * (2 * M - n - 1) + 2 * (2 * M - 1) * ((M - a) * (n - M - a)) := by
    grind
  have ht_nonneg : 0 ≤ (2 * M - n) * (2 * M - n - 1) := by
    by_cases ht0 : 2 * M - n = 0
    · rw [ht0]; simp
    · have : 1 ≤ 2 * M - n := by omega
      exact Int.mul_nonneg (by omega) (by omega)
  have hterm1 : 0 ≤ M * (2 * M - n) * (2 * M - n - 1) := by
    have : M * (2 * M - n) * (2 * M - n - 1) = M * ((2 * M - n) * (2 * M - n - 1)) := by grind
    rw [this]
    exact Int.mul_nonneg (by omega) ht_nonneg
  have hprod_nonneg : 0 ≤ (M - a) * (n - M - a) :=
    Int.mul_nonneg (by omega) (by omega)
  have hterm2 : 0 ≤ 2 * (2 * M - 1) * ((M - a) * (n - M - a)) :=
    Int.mul_nonneg (by omega) hprod_nonneg
  refine ⟨by omega, hid, ?_⟩
  intro hn2M ha_lt
  subst hn2M
  have hid2 : M * (2 * M) * (2 * M - 1) - 2 * (2 * M - 1) * a * (2 * M - a) =
      2 * (2 * M - 1) * ((M - a) * (M - a)) := by grind
  rw [hid2]
  exact Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))

/-- **Convex Lower-Envelope Low-Split Polynomial Identity (`a ≤ b < M`, `M < n < 2M`, `M ≥ 2`):**
    Writing `t = 2M - n ∈ {1, ..., M - 1}`, the cleared-denominator excess of
    `S_{h-1}(a) + S_{h-1}(b) + 1 - 2ab/(n(n-1))` above `S_h(n)` equals
    `n * t * (M - t) + (M - 1) * (2M - 1) * (b - a)^2 > 0` STRICTLY! -/
theorem lower_envelope_step_lo (M n a b : Int) (hM : 2 ≤ M) (hab : a + b = n)
    (hn_lo : M < n) (hn_hi : n < 2 * M) :
    let t := 2 * M - n
    (2 * M * (M - 1) + t) * n * (n - 1) - 4 * a * b * (M - 1) * (2 * M - 1) =
      n * t * (M - t) + (M - 1) * (2 * M - 1) * ((b - a) * (b - a)) ∧
    0 < (2 * M * (M - 1) + t) * n * (n - 1) - 4 * a * b * (M - 1) * (2 * M - 1) := by
  dsimp only
  have hid :
      (2 * M * (M - 1) + (2 * M - n)) * n * (n - 1) - 4 * a * b * (M - 1) * (2 * M - 1) =
      n * (2 * M - n) * (M - (2 * M - n)) + (M - 1) * (2 * M - 1) * ((b - a) * (b - a)) := by
    grind
  have h1 : 0 < n * (2 * M - n) * (M - (2 * M - n)) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have hsq : 0 ≤ (b - a) * (b - a) := by
    by_cases hle : a ≤ b
    · exact Int.mul_nonneg (by omega) (by omega)
    · have : (b - a) * (b - a) = (a - b) * (a - b) := by grind
      rw [this]
      exact Int.mul_nonneg (by omega) (by omega)
  have hpos_coeff : 0 < (M - 1) * (2 * M - 1) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 ≤ (M - 1) * (2 * M - 1) * ((b - a) * (b - a)) :=
    Int.mul_nonneg (Int.le_of_lt hpos_coeff) hsq
  exact ⟨hid, by omega⟩

end OLA
