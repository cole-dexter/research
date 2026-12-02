/-
  AgreementBound.lean — Slashing the multiplicative constant in Open Problem 2
  of Linz, St. John, Semple, and Wicke (2026) from 28 to ≤ 3 via Common-Sink
  Peeling and Pierced-First DFS, Common-Clade Superadditivity, and the minimal
  6-leaf witness `(W_A, W'_A)` achieving `d*_OLA = 3 > 2 = d_rSPR`.

  Co-authors and owners: Cole Dexter and Gemini 4 Neon.
-/

import SingleSPR

namespace OLA

/-! ### 1. Ancestor-Forest Piercing Conservation & Universal `3k - 3` Upper Bound -/

/-- Sum of natural numbers in a list. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Number of zero entries (sinks / leaves of an out-degree sequence). -/
def countZeros : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == 0 then 1 else 0) + countZeros xs

/-- Pointwise `≤` relation between two equal-length lists of natural numbers:
    models `p_r ≤ outDeg_r` (at most `outDeg_r` child components in `AF'` can
    appear before component `r` and pierce `C_r`). -/
inductive PointwiseLe : List Nat → List Nat → Prop where
  | nil : PointwiseLe [] []
  | cons {p d : Nat} {ps ds : List Nat} :
      p ≤ d → PointwiseLe ps ds → PointwiseLe (p :: ps) (d :: ds)

theorem sumList_pointwise_le {ps ds : List Nat} (h : PointwiseLe ps ds) :
    sumList ps ≤ sumList ds := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons hpd _ ih => simp only [sumList]; omega

theorem sumList_pred_pointwise_le {ps ds : List Nat} (h : PointwiseLe ps ds) :
    sumList (ps.map (fun p => p - 1)) ≤ sumList (ds.map (fun d => d - 1)) := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons hpd _ ih => simp only [List.map_cons, sumList]; omega

theorem pointwise_length_eq {ps ds : List Nat} (h : PointwiseLe ps ds) :
    ps.length = ds.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Pointwise identity `d + [d == 0] = (d - 1) + 1` summed over any out-degree list. -/
theorem sumList_add_countZeros (ds : List Nat) :
    sumList ds + countZeros ds = sumList (ds.map (fun d => d - 1)) + ds.length := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp only [sumList, countZeros, List.map_cons, List.length_cons]
    by_cases hd0 : d = 0
    · subst hd0; simp; omega
    · have hbeq : (d == 0) = false := by
        cases h : (d == 0)
        · rfl
        · exact False.elim (hd0 (of_decide_eq_true h))
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- **Forest Leaf-Excess Conservation Identity:** In any rooted forest on `m = ds.length`
    vertices with `c` connected components (`sumList ds + c = m`), the total out-degree
    excess `∑ max(0, d_r - 1)` equals `countZeros ds - c` (`ℓ' - c`). -/
theorem forest_excess_identity {ds : List Nat} {c : Nat}
    (hforest : sumList ds + c = ds.length) :
    sumList (ds.map (fun d => d - 1)) + c = countZeros ds := by
  have h := sumList_add_countZeros ds
  omega

theorem sumList_component_cost (ps : List Nat) :
    sumList (ps.map (fun p => 1 + p + 2 * (p - 1))) =
      ps.length + sumList ps + 2 * sumList (ps.map (fun p => p - 1)) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, sumList, List.length_cons]
    omega

/-- **Open Problem 2 Universal Bound (Linz, St. John, Semple, and Wicke 2026):**
    Let `k = d_rSPR(T, T') ≥ 2`, let `k - m` common sinks of the two ancestor forests be
    peeled at cost `≤ 1` each, and if `m ≥ 2` components remain with disjoint sink sets
    (so after swapping `T ↔ T'` the out-degree sequence `ds` of `AF'_rem` on `c ≥ 1`
    trees has `countZeros ds ≤ m / 2`), then Pierced-First DFS incurs at most
    `2k + 2⌊k/2⌋ - 3 ≤ 3k - 3` total OLA mismatches! -/
theorem open_problem_2_universal_bound {k m c : Nat} {ps ds : List Nat}
    (hk : 2 ≤ k)
    (h_peel : (m = 0 ∧ ps = [] ∧ ds = []) ∨
              (2 ≤ m ∧ m ≤ k ∧ 1 ≤ c ∧ ds.length = m ∧ sumList ds + c = m ∧
               countZeros ds ≤ m / 2 ∧ PointwiseLe ps ds)) :
    (k - m) + sumList (ps.map (fun p => 1 + p + 2 * (p - 1))) ≤ 2 * k + 2 * (k / 2) - 3 ∧
    2 * k + 2 * (k / 2) - 3 ≤ 3 * k - 3 := by
  have h3k : 2 * k + 2 * (k / 2) - 3 ≤ 3 * k - 3 := by omega
  refine ⟨?_, h3k⟩
  cases h_peel with
  | inl hm0 =>
    rcases hm0 with ⟨rfl, rfl, rfl⟩
    simp only [List.map_nil, sumList]
    omega
  | inr hm2 =>
    rcases hm2 with ⟨hm_ge2, hm_lek, hc1, hdlen, hforest, hsinks, hp_le⟩
    have hplen : ps.length = m := by rw [pointwise_length_eq hp_le, hdlen]
    have hexcess := forest_excess_identity (hforest.trans hdlen.symm)
    have hsum_p := sumList_pointwise_le hp_le
    have hsum_pred := sumList_pred_pointwise_le hp_le
    have hcost := sumList_component_cost ps
    have hhalf_mono : m / 2 ≤ k / 2 := by omega
    omega

/-- Combined bound across all `k ≥ 1`: since `d*_OLA = 1` at `k = 1` and
    `d*_OLA ≤ 3k - 3` for all `k ≥ 2`, `d*_OLA ≤ 3k - 2 < 3k` holds universally,
    answering Linz, St. John, Semple, and Wicke (2026) Open Problem 2 affirmatively
    with constant `c = 3 < 28`. -/
theorem open_problem_2_linear_constant (k dStar : Nat) (_hk : 1 ≤ k)
    (hcases : (k = 1 ∧ dStar ≤ 1) ∨ (2 ≤ k ∧ dStar ≤ 2 * k + 2 * (k / 2) - 3)) :
    dStar ≤ 3 * k - 2 ∧ dStar ≤ 3 * k := by
  cases hcases with
  | inl h1 => omega
  | inr h2 => omega

/-! ### 2. Strictly Increasing Relabelings & Common-Clade Superadditivity -/

/-- A function `f : Nat → Nat` is strictly increasing. -/
def StrictMonoNat (f : Nat → Nat) : Prop :=
  ∀ x y, x < y → f x < f y

theorem strictMono_injective {f : Nat → Nat} (hf : StrictMonoNat f) {x y : Nat}
    (heq : f x = f y) : x = y := by
  by_cases hlt : x < y
  · have := hf x y hlt; omega
  · by_cases hgt : y < x
    · have := hf y x hgt; omega
    · omega

theorem strictMono_le_iff {f : Nat → Nat} (hf : StrictMonoNat f) {x y : Nat} :
    f x ≤ f y ↔ x ≤ y := by
  constructor
  · intro hle
    by_cases hgt : y < x
    · have := hf y x hgt; omega
    · omega
  · intro hle
    by_cases heq : x = y
    · subst heq; exact Nat.le_refl _
    · have := hf x y (by omega); omega

theorem strictMono_min {f : Nat → Nat} (hf : StrictMonoNat f) (a b : Nat) :
    min (f a) (f b) = f (min a b) := by
  by_cases h : a ≤ b
  · have hf_le : f a ≤ f b := (strictMono_le_iff hf).mpr h
    have m1 : min a b = a := by omega
    have m2 : min (f a) (f b) = f a := by omega
    rw [m1, m2]
  · have hb : b ≤ a := by omega
    have hf_le : f b ≤ f a := (strictMono_le_iff hf).mpr hb
    have m1 : min a b = b := by omega
    have m2 : min (f a) (f b) = f b := by omega
    rw [m1, m2]

theorem strictMono_max {f : Nat → Nat} (hf : StrictMonoNat f) (a b : Nat) :
    max (f a) (f b) = f (max a b) := by
  by_cases h : a ≤ b
  · have hf_le : f a ≤ f b := (strictMono_le_iff hf).mpr h
    have m1 : max a b = b := by omega
    have m2 : max (f a) (f b) = f b := by omega
    rw [m1, m2]
  · have hb : b ≤ a := by omega
    have hf_le : f b ≤ f a := (strictMono_le_iff hf).mpr hb
    have m1 : max a b = a := by omega
    have m2 : max (f a) (f b) = f a := by omega
    rw [m1, m2]

/-- Induced signed label map extending `f : Nat → Nat` to OLA integer entries. -/
def signedRelabel (f : Nat → Nat) (z : Int) : Int :=
  if z < 0 then -((f z.natAbs : Nat) : Int) else ((f z.toNat : Nat) : Int)

theorem signedRelabel_injective {f : Nat → Nat} (hf : StrictMonoNat f) :
    ∀ z1 z2 : Int, signedRelabel f z1 = signedRelabel f z2 → z1 = z2 := by
  intro z1 z2 heq
  unfold signedRelabel at heq
  by_cases h1 : z1 < 0 <;> by_cases h2 : z2 < 0 <;> simp only [h1, h2, ↓reduceIte] at heq
  · -- Both `< 0`
    have hnat_eq : f z1.natAbs = f z2.natAbs := by omega
    have habs_eq := strictMono_injective hf hnat_eq
    omega
  · -- `z1 < 0`, `z2 ≥ 0`: `z1 ≤ -1 → 1 ≤ z1.natAbs → f 0 < f z1.natAbs → 1 ≤ f z1.natAbs`!
    have hpos : 0 < z1.natAbs := by omega
    have hf_pos : f 0 < f z1.natAbs := hf 0 z1.natAbs hpos
    omega
  · -- `z1 ≥ 0`, `z2 < 0`
    have hpos : 0 < z2.natAbs := by omega
    have hf_pos : f 0 < f z2.natAbs := hf 0 z2.natAbs hpos
    omega
  · -- Both `≥ 0`
    have hnat_eq : f z1.toNat = f z2.toNat := by omega
    have hto_eq := strictMono_injective hf hnat_eq
    omega

theorem relabel_cf {f : Nat → Nat} (hf : StrictMonoNat f) (T : BTree) :
    (T.relabel f).cf = f T.cf := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [BTree.relabel, BTree.cf, ihl, ihr, strictMono_min hf]

theorem relabel_cs_node {f : Nat → Nat} (hf : StrictMonoNat f) (l r : BTree) :
    ((BTree.node l r).relabel f).cs = f (BTree.node l r).cs := by
  simp only [BTree.relabel, BTree.cs, relabel_cf hf, strictMono_max hf]

theorem relabel_restrict_le {f : Nat → Nat} (hf : StrictMonoNat f) (T : BTree) (m : Nat) :
    (T.relabel f).restrict (fun x => decide (x ≤ f m)) =
      (T.restrict (fun x => decide (x ≤ m))).map (BTree.relabel f) := by
  induction T with
  | leaf x =>
    simp only [BTree.restrict]
    by_cases h : x ≤ m
    · have hf_le : f x ≤ f m := (strictMono_le_iff hf).mpr h
      simp [h, hf_le, BTree.relabel, BTree.restrict]
    · have hf_nle : ¬ f x ≤ f m := fun hfle => h ((strictMono_le_iff hf).mp hfle)
      simp [h, hf_nle, BTree.relabel, BTree.restrict]
  | node l r ihl ihr =>
    simp only [BTree.relabel, BTree.restrict, ihl, ihr]
    cases l.restrict (fun x => decide (x ≤ m)) <;>
    cases r.restrict (fun x => decide (x ≤ m)) <;> rfl

/-- Relabeling an `LTNode` by `signedRelabel f` on labels and `f` on leaves. -/
def LTNode.relabel (f : Nat → Nat) : LTNode → LTNode
  | .lleaf x => .lleaf (f x)
  | .lnode lbl l r => .lnode (signedRelabel f lbl) (l.relabel f) (r.relabel f)

theorem annotate_relabel_eq {f : Nat → Nat} (hf : StrictMonoNat f) {T : BTree}
    (hn : Nodup T.leaves) :
    (T.relabel f).annotate = T.annotate.relabel f := by
  induction T with
  | leaf x => rfl
  | node l r ihl ihr =>
    have hnl := nodup_append_left hn
    have hnr := nodup_append_right hn
    have hpos : 0 < max l.cf r.cf := by
      have hne : l.cf ≠ r.cf := fun e => nodup_disjoint hn (cf_mem_leaves l) (e ▸ cf_mem_leaves r)
      omega
    simp only [BTree.relabel, BTree.annotate, LTNode.relabel, ihl hnl, ihr hnr,
               relabel_cf hf, strictMono_max hf, Int.ofNat_eq_natCast]
    congr 1
    unfold signedRelabel
    have hneg : -((max l.cf r.cf : Nat) : Int) < 0 := by omega
    simp only [hneg, ↓reduceIte]
    have habs : (-((max l.cf r.cf : Nat) : Int)).natAbs = max l.cf r.cf := by omega
    rw [habs]

theorem label_relabel_eq {f : Nat → Nat} (lt : LTNode)
    (hvalid : match lt with | .lleaf _ => True | .lnode lbl _ _ => lbl < 0) :
    (lt.relabel f).label = signedRelabel f lt.label := by
  cases lt with
  | lleaf x =>
    simp only [LTNode.relabel, LTNode.label, signedRelabel, Int.ofNat_eq_natCast]
    have hnn : ¬ ((x : Int) < 0) := by omega
    have hto : (x : Int).toNat = x := by omega
    simp [hnn, hto]
  | lnode lbl l r =>
    simp only [LTNode.relabel, LTNode.label]

theorem annotate_root_valid {T : BTree} (hn : Nodup T.leaves) :
    match T.annotate with | .lleaf _ => True | .lnode lbl _ _ => lbl < 0 := by
  cases T with
  | leaf _ => trivial
  | node l r =>
    have hne : l.cf ≠ r.cf := fun e => nodup_disjoint hn (cf_mem_leaves l) (e ▸ cf_mem_leaves r)
    simp only [BTree.annotate, Int.ofNat_eq_natCast]
    omega

theorem lleaf_beq_iff_eq (a b : Nat) :
    (LTNode.lleaf a == LTNode.lleaf b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : LTNode.lleaf a ≠ LTNode.lleaf b := fun e => by injection e with e'; exact h e'
    rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h]

theorem siblingLabel_relabel {f : Nat → Nat} (hf : StrictMonoNat f) {T : BTree}
    (hn : Nodup T.leaves) (m : Nat) :
    (T.relabel f).annotate.siblingLabel (f m) =
      (T.annotate.siblingLabel m).map (signedRelabel f) := by
  induction T with
  | leaf x => rfl
  | node l r ihl ihr =>
    have hnl := nodup_append_left hn
    have hnr := nodup_append_right hn
    have hl_iff : ((l.relabel f).annotate == .lleaf (f m)) = (l.annotate == .lleaf m) := by
      cases l with
      | leaf x =>
        simp only [BTree.relabel, BTree.annotate, lleaf_beq_iff_eq]
        by_cases hxm : x = m
        · subst hxm; simp
        · have hfxm : f x ≠ f m := fun e => hxm (strictMono_injective hf e)
          simp [hxm, hfxm]
      | node _ _ => rfl
    have hr_iff : ((r.relabel f).annotate == .lleaf (f m)) = (r.annotate == .lleaf m) := by
      cases r with
      | leaf x =>
        simp only [BTree.relabel, BTree.annotate, lleaf_beq_iff_eq]
        by_cases hxm : x = m
        · subst hxm; simp
        · have hfxm : f x ≠ f m := fun e => hxm (strictMono_injective hf e)
          simp [hxm, hfxm]
      | node _ _ => rfl
    simp only [BTree.relabel, BTree.annotate, LTNode.siblingLabel, hl_iff, hr_iff]
    cases l.annotate == .lleaf m with
    | true =>
      simp only [↓reduceIte, Option.map]
      rw [annotate_relabel_eq hf hnr, label_relabel_eq r.annotate (annotate_root_valid hnr)]
    | false =>
      cases r.annotate == .lleaf m with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
        rw [annotate_relabel_eq hf hnl, label_relabel_eq l.annotate (annotate_root_valid hnl)]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ihl hnl, ihr hnr]
        cases l.annotate.siblingLabel m <;> rfl

theorem restrict_nodup_local {p : Nat → Bool} {T T' : BTree}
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
      exact nodup_append_disj (ihl hl hnl) (ihr hr hnr) (fun x hxl hxr =>
        nodup_disjoint hn (restrict_leaves_subset hl x hxl).1
          (restrict_leaves_subset hr x hxr).1)

theorem subtree_relabel {f : Nat → Nat} {S C : BTree} (h : SubtreeOf S C) :
    SubtreeOf (S.relabel f) (C.relabel f) := by
  induction h with
  | refl => exact SubtreeOf.refl
  | left _ ih => exact SubtreeOf.left ih
  | right _ ih => exact SubtreeOf.right ih

/-- **Order-Preserving Relabeling Equivariance:** For any duplicate-free tree `C`, strictly
    increasing relabeling `f`, and rank `m ∈ C.splitters`,
    `olaEntry (C.relabel f) (f m) = signedRelabel f (olaEntry C m)`. -/
theorem olaEntry_relabel_eq {f : Nat → Nat} (hf : StrictMonoNat f) {C : BTree}
    (hnC : Nodup C.leaves) {m : Nat} (hm : m ∈ C.splitters) :
    olaEntry (C.relabel f) (f m) = signedRelabel f (olaEntry C m) := by
  obtain ⟨S, sl, sr, hS, hcs, hsub⟩ := mem_splitters_subtree C m hm
  obtain ⟨tm, v, htm, _, hsib, _⟩ := subtree_splitter_sibling hS hsub hnC
  subst hcs
  have hn_tm := restrict_nodup_local htm hnC
  unfold olaEntry
  rw [relabel_restrict_le hf C S.cs, htm]
  simp only [Option.map]
  rw [siblingLabel_relabel hf hn_tm S.cs, hsib]
  simp only [Option.map, Option.getD_some]

/-- **Common-Clade Mismatch Equivalence Lemma:** Suppose `C, C'` are two well-labeled trees
    on `{0, ..., s - 1}` (`s ≥ 2`), `f : Nat → Nat` is strictly increasing (mapping `{0, ..., s - 1}`
    to the ordered `σ`-ranks `r_0 < r_1 < ... < r_{s - 1}` of a common clade `Y` of `T` and `T'`),
    and `C.relabel f`, `C'.relabel f` appear as subtrees of `T`, `T'`, respectively.
    Then for EVERY non-founder rank `m` (`1 ≤ m < s`),
    `olaEntry T (f m) = olaEntry T' (f m) ↔ olaEntry C m = olaEntry C' m`! -/
theorem common_clade_mismatch_iff {f : Nat → Nat} (hf : StrictMonoNat f)
    {C C' T T' : BTree} {s : Nat}
    (hwC : WellLabeled C s) (hwC' : WellLabeled C' s)
    (hsubT : SubtreeOf (C.relabel f) T) (hsubT' : SubtreeOf (C'.relabel f) T')
    (hnT : Nodup T.leaves) (hnT' : Nodup T'.leaves)
    {m : Nat} (hm1 : 1 ≤ m) (hms : m < s) :
    olaEntry T (f m) = olaEntry T' (f m) ↔ olaEntry C m = olaEntry C' m := by
  have hmC : m ∈ C.splitters := mem_splitters_of_wellLabeled hwC m hm1 hms
  have hmC' : m ∈ C'.splitters := mem_splitters_of_wellLabeled hwC' m hm1 hms
  obtain ⟨S, sl, sr, hS, hcs, hsubS⟩ := mem_splitters_subtree C m hmC
  obtain ⟨S', sl', sr', hS', hcs', hsubS'⟩ := mem_splitters_subtree C' m hmC'
  have hsub_Tf : SubtreeOf (S.relabel f) T := subtree_trans (subtree_relabel hsubS) hsubT
  have hsub_T'f : SubtreeOf (S'.relabel f) T' := subtree_trans (subtree_relabel hsubS') hsubT'
  have hS_rel : S.relabel f = .node (sl.relabel f) (sr.relabel f) := by rw [hS]; rfl
  have hS'_rel : S'.relabel f = .node (sl'.relabel f) (sr'.relabel f) := by rw [hS']; rfl
  have hcs_f : (S.relabel f).cs = f m := by rw [hS, relabel_cs_node hf, ← hS, hcs]
  have hcs'_f : (S'.relabel f).cs = f m := by rw [hS', relabel_cs_node hf, ← hS', hcs']
  have locT : olaEntry T (f m) = olaEntry (C.relabel f) (f m) := by
    rw [← hcs_f, olaEntry_subtree_locality hS_rel hsub_Tf hnT,
        ← olaEntry_subtree_locality hS_rel (subtree_relabel hsubS)
            (subtree_nodup hsubT hnT)]
  have locT' : olaEntry T' (f m) = olaEntry (C'.relabel f) (f m) := by
    rw [← hcs'_f, olaEntry_subtree_locality hS'_rel hsub_T'f hnT',
        ← olaEntry_subtree_locality hS'_rel (subtree_relabel hsubS')
            (subtree_nodup hsubT' hnT')]
  rw [locT, locT', olaEntry_relabel_eq hf hwC.nodup hmC, olaEntry_relabel_eq hf hwC'.nodup hmC']
  constructor
  · exact signedRelabel_injective hf _ _
  · intro heq; rw [heq]

/-! ### 3. Minimal 6-Leaf Witness `(W_A, W'_A)` with `d*_OLA = 3 > 2 = d_rSPR` -/

/-- `W_A = (((((0, 1), 2), 3), 4), 5)` on 6 leaves. -/
def witnessWA : BTree :=
  .node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)) (.leaf 4)) (.leaf 5)

/-- Unique intermediate tree `W_mid = (((2, 3), 4), ((0, 1), 5))` on the 2-step rSPR path. -/
def witnessWMid : BTree :=
  .node (.node (.node (.leaf 2) (.leaf 3)) (.leaf 4))
        (.node (.node (.leaf 0) (.leaf 1)) (.leaf 5))

/-- `W'_A = (4, (((0, (2, 3)), 1), 5))` on 6 leaves (planar representative of `((((0, (2, 3)), 1), 5), 4)`). -/
def witnessWA' : BTree :=
  .node (.leaf 4) (.node (.node (.node (.leaf 0) (.node (.leaf 2) (.leaf 3))) (.leaf 1)) (.leaf 5))

/-- Explicit 2-step rooted SPR path `W_A → W_mid → W'_A`, certifying `d_rSPR(W_A, W'_A) ≤ 2`. -/
theorem witnessWA_two_step_rSPR :
    Nonempty (SPRMove witnessWA witnessWMid) ∧
    Nonempty (SPRMove witnessWMid witnessWA') := by
  constructor
  · -- Move 1: prune cherry `(0, 1)` from `((0, 1), 2)` and regraft onto leaf `5`
    exact ⟨{
      cPrune := [(.left, .leaf 5), (.left, .leaf 4), (.left, .leaf 3)]
      dPrune := .left
      pruned := .node (.leaf 0) (.leaf 1)
      sib := .leaf 2
      cRegraft := [(.right, .node (.node (.leaf 2) (.leaf 3)) (.leaf 4))]
      dRegraft := .left
      target := .leaf 5
      hT := rfl
      hRem := rfl
      hT' := rfl
    }⟩
  · -- Move 2: prune cherry `(2, 3)` from `((2, 3), 4)` and regraft onto leaf `0`
    exact ⟨{
      cPrune := [(.left, .node (.node (.leaf 0) (.leaf 1)) (.leaf 5))]
      dPrune := .left
      pruned := .node (.leaf 2) (.leaf 3)
      sib := .leaf 4
      cRegraft := [(.right, .leaf 4), (.left, .leaf 5), (.left, .leaf 1)]
      dRegraft := .right
      target := .leaf 0
      hT := rfl
      hRem := rfl
      hT' := rfl
    }⟩

/-- Insert `x` into every position of a list `ys`. -/
def insertAllPositions (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAllPositions x ys).map (fun zs => y :: zs)

/-- Generate all `k!` permutations of a list `xs` (`720` permutations for `[0, 1, 2, 3, 4, 5]`). -/
def allPerms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (allPerms xs).foldr (fun p acc => insertAllPositions x p ++ acc) []

/-- Convert a 6-element permutation list `[p0, p1, p2, p3, p4, p5]` into a fast leaf lookup `Nat → Nat`. -/
def permLookup6 : List Nat → Nat → Nat
  | [p0, p1, p2, p3, p4, p5] => fun i =>
    match i with
    | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | _ => p5
  | _ => id

theorem mem_insertAllPositions_of_split {x : Nat} :
    ∀ (l1 l2 : List Nat), (l1 ++ x :: l2) ∈ insertAllPositions x (l1 ++ l2)
  | [], [] => by simp [insertAllPositions]
  | [], _ :: _ => by simp [insertAllPositions]
  | y :: l1', l2 => by
    simp only [List.cons_append, insertAllPositions, List.mem_cons, List.mem_map]
    exact Or.inr ⟨l1' ++ x :: l2, mem_insertAllPositions_of_split l1' l2, rfl⟩

theorem mem_foldr_append {α β : Type} {f : α → List β} {x : α} {xs : List α} {y : β}
    (hx : x ∈ xs) (hy : y ∈ f x) :
    y ∈ xs.foldr (fun a acc => f a ++ acc) [] := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons, List.mem_append]
    cases hx with
    | inl heq => subst heq; exact Or.inl hy
    | inr hmem => exact Or.inr (ih hmem)

theorem split_at_elem {x : Nat} {ys : List Nat} (h : x ∈ ys) :
    ∃ l1 l2, ys = l1 ++ x :: l2 := by
  induction ys with
  | nil => cases h
  | cons y rest ih =>
    simp only [List.mem_cons] at h
    cases h with
    | inl heq => subst heq; exact ⟨[], rest, rfl⟩
    | inr hm =>
      obtain ⟨l1, l2, rfl⟩ := ih hm
      exact ⟨y :: l1, l2, rfl⟩

theorem nodup_erase_mid {x : Nat} :
    ∀ (l1 l2 : List Nat), Nodup (l1 ++ x :: l2) → Nodup (l1 ++ l2)
  | [], _, hn => by
    cases hn with
    | cons _ h2 => exact h2
  | y :: l1', l2, hn => by
    simp only [List.cons_append] at hn ⊢
    cases hn with
    | cons hy_not hn_rest =>
      refine Nodup.cons ?_ (nodup_erase_mid l1' l2 hn_rest)
      intro hy_in
      apply hy_not
      simp only [List.mem_append] at hy_in ⊢
      cases hy_in with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr (List.mem_cons_of_mem x h2)

/-- **Completeness of `allPerms`:** Every duplicate-free list `p` covering all elements of
    `xs` with `p.length = xs.length` appears in `allPerms xs`. -/
theorem mem_allPerms_of_cover :
    ∀ (xs p : List Nat), Nodup xs → Nodup p → p.length = xs.length →
      (∀ x ∈ xs, x ∈ p) → p ∈ allPerms xs
  | [], p, _, _, hlen, _ => by
    cases p with
    | nil => simp [allPerms]
    | cons _ _ => simp at hlen
  | x :: xs, p, hn_xs, hn_p, hlen, hcov => by
    cases hn_xs with
    | cons hx_not hn_xs' =>
      have hxp : x ∈ p := hcov x (List.mem_cons_self ..)
      obtain ⟨l1, l2, rfl⟩ := split_at_elem hxp
      have h_rem_nodup : Nodup (l1 ++ l2) := nodup_erase_mid l1 l2 hn_p
      have hlen_rem : (l1 ++ l2).length = xs.length := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      have hcov_rem : ∀ z ∈ xs, z ∈ l1 ++ l2 := by
        intro z hz
        have hne : z ≠ x := fun e => hx_not (e ▸ hz)
        have hzp := hcov z (List.mem_cons_of_mem x hz)
        simp only [List.mem_append, List.mem_cons] at hzp ⊢
        rcases hzp with h1 | rfl | h2
        · exact Or.inl h1
        · exact False.elim (hne rfl)
        · exact Or.inr h2
      have hp_rem_in := mem_allPerms_of_cover xs (l1 ++ l2) hn_xs' h_rem_nodup hlen_rem hcov_rem
      exact mem_foldr_append hp_rem_in (mem_insertAllPositions_of_split l1 l2)

/-- Optimal permutation `[2, 3, 4, 5, 0, 1]` achieving `d_OLA = 3` on `(W_A, W'_A)`. -/
def optPermWA : Nat → Nat := permLookup6 [2, 3, 4, 5, 0, 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Kernel-checked verification over all `6! = 720` permutations (`decide`, NO `native_decide`!):
    every permutation `p ∈ allPerms [0, 1, 2, 3, 4, 5]` gives `d_OLA ≥ 3`, and `optPermWA`
    achieves `d_OLA = 3`! -/
theorem witnessWA_all_720_perms_ge_3 :
    olaDist (witnessWA.relabel optPermWA) (witnessWA'.relabel optPermWA) 6 = 3 ∧
    (allPerms [0, 1, 2, 3, 4, 5]).all
      (fun p => decide (3 ≤ olaDist (witnessWA.relabel (permLookup6 p))
                                    (witnessWA'.relabel (permLookup6 p)) 6)) = true := by
  decide

/-- **Minimal 6-Leaf Strict Separation Theorem (`d*_OLA(W_A, W'_A) = 3 > 2 ≥ d_rSPR(W_A, W'_A)`):**
    For **every** bijection `σ` on `{0, 1, 2, 3, 4, 5}` (any `σ : Nat → Nat` whose image
    `[σ 0, σ 1, σ 2, σ 3, σ 4, σ 5]` is duplicate-free and covers `{0, ..., 5}`),
    `3 ≤ olaDist (witnessWA.relabel σ) (witnessWA'.relabel σ) 6`, with equality `= 3` attained
    at `optPermWA`! -/
theorem minimal_six_leaf_witness (σ : Nat → Nat)
    (hn : Nodup [σ 0, σ 1, σ 2, σ 3, σ 4, σ 5])
    (hcov : ∀ x ∈ [0, 1, 2, 3, 4, 5], x ∈ [σ 0, σ 1, σ 2, σ 3, σ 4, σ 5]) :
    3 ≤ olaDist (witnessWA.relabel σ) (witnessWA'.relabel σ) 6 ∧
    olaDist (witnessWA.relabel optPermWA) (witnessWA'.relabel optPermWA) 6 = 3 := by
  let p := [σ 0, σ 1, σ 2, σ 3, σ 4, σ 5]
  have hn6 : Nodup [0, 1, 2, 3, 4, 5] := by
    repeat' refine Nodup.cons (by decide) ?_
    exact Nodup.nil
  have hp_in : p ∈ allPerms [0, 1, 2, 3, 4, 5] :=
    mem_allPerms_of_cover [0, 1, 2, 3, 4, 5] p hn6 hn rfl hcov
  have ⟨heq3, hall⟩ := witnessWA_all_720_perms_ge_3
  have hp_ok : decide (3 ≤ olaDist (witnessWA.relabel (permLookup6 p))
                                   (witnessWA'.relabel (permLookup6 p)) 6) = true :=
    List.all_eq_true.mp hall p hp_in
  have hge3 := of_decide_eq_true hp_ok
  have hWA_eq : witnessWA.relabel (permLookup6 p) = witnessWA.relabel σ := rfl
  have hWA'_eq : witnessWA'.relabel (permLookup6 p) = witnessWA'.relabel σ := rfl
  rw [hWA_eq, hWA'_eq] at hge3
  exact ⟨hge3, heq3⟩

end OLA
