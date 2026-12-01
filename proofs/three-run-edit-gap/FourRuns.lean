/- Cole Dexter and GPT 6.2 Astra. Companion to Alfuraidan–Algarni–Echi,
   doi:10.1051/ita/2026020, §6. Rebuild with proofs/three-run-edit-gap/check.sh. -/
import ThreeRuns

/-! The exact gap at deficit four for words with at least three adjacent
repetitions. Natural-number coordinates outside the finite word are unused. -/

namespace ThreeRunGap

variable {α : Type*} [DecidableEq α]

private def cutWord (n : ℕ) (w : ℕ → α) (i : Fin n) : α := w i.val

private lemma length_le (M : Matching n) : M.length ≤ n := by
  simpa using Fintype.card_le_of_injective M.src M.src.injective

private lemma cross_length (M : Matching n) (u : Fin n → α) : M.cross u ≤ M.length := by
  simpa [Matching.cross, Pairing.subst] using Finset.card_filter_le
    (Finset.univ : Finset (Fin M.length)) (fun i => u (M.src i) ≠ u (M.dst i))

private lemma all_cross (M : Matching n) (u : Fin n → α) :
    M.cross u = M.length ↔ ∀ i, u (M.src i) ≠ u (M.dst i) := by
  simpa [Matching.cross, Pairing.subst] using
    (Finset.card_filter_eq_iff (s := Finset.univ) (p := fun i => u (M.src i) ≠ u (M.dst i)))

omit [DecidableEq α] in
private lemma same_double (w : ℕ → α) {a i j : ℕ} (h : w a = w (a+1))
    (hi : a ≤ i ∧ i ≤ a+1) (hj : a ≤ j ∧ j ≤ a+1) : w i = w j := by
  have xi : i = a ∨ i = a+1 := by omega
  have xj : j = a ∨ j = a+1 := by omega
  rcases xi with hi | hi <;> rcases xj with hj | hj <;> simp [hi,hj,h]

private theorem offset_mono {l n : ℕ} (f : Fin l ↪o Fin n) :
    Monotone (fun i => (f i).val - i.val) := by
  cases l with
  | zero => exact fun i => Fin.elim0 i
  | succ l =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have inc : (f i.castSucc).val < (f i.succ).val := f.strictMono i.castSucc_lt_succ
    change (f i.castSucc).val - i.val ≤ (f i.succ).val - (i.val+1)
    omega

private theorem zero_skip (M : Matching n) (u : Fin n → α) (hk : M.skips = 0) :
    M.cross u = 0 := by
  change n-M.length = 0 at hk
  have same (i : Fin M.length) : M.src i = M.dst i := by
    have h := rank_bounds M.src i
    have h' := rank_bounds M.dst i
    apply Fin.ext
    omega
  simp [Matching.cross, Pairing.subst, same]

private theorem one_skip (M : Matching n) (w : ℕ → α) {p r q : ℕ}
    (pr : p < r) (rq : r < q) (bound : q+1 < n) (hp : w p = w (p+1)) (hr : w r = w (r+1))
    (hq : w q = w (q+1)) (hk : M.skips = 1) : M.cross (cutWord n w) + 3 ≤ M.length := by
  change n-M.length = 1 at hk
  let ip : Fin M.length := ⟨p, by omega⟩
  let ir : Fin M.length := ⟨r, by omega⟩
  let iq : Fin M.length := ⟨q, by omega⟩
  let good := Finset.univ.filter (fun i : Fin M.length => w (M.src i).val = w (M.dst i).val)
  have mem (i : Fin M.length) (hi : w i.val = w (i.val+1)) : i ∈ good := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, same_double w hi ?_ ?_⟩
    · have h := rank_bounds M.src i
      omega
    · have h := rank_bounds M.dst i
      omega
  have injP : ip ≠ ir := by intro h; have eq := congrArg Fin.val h; change p = r at eq; omega
  have injQ : ip ≠ iq := by intro h; have eq := congrArg Fin.val h; change p = q at eq; omega
  have injR : ir ≠ iq := by intro h; have eq := congrArg Fin.val h; change r = q at eq; omega
  have sub : {ip,ir,iq} ⊆ good := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem _ hp
    · exact mem _ hr
    · exact mem _ hq
  have three : 3 ≤ good.card := by simpa [injP,injQ,injR] using Finset.card_le_card sub
  have tot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin M.length))) (fun i => w (M.src i).val ≠ w (M.dst i).val)
  simp only [not_not, Finset.card_univ, Fintype.card_fin] at tot
  change M.cross (cutWord n w)+good.card = M.length at tot
  omega

/-- Every optimal alignment attaining deficit four on a word with three
adjacent-equal positions skips exactly twice, and every selected pair differs. -/
private theorem score_four (M : Matching n) (w : ℕ → α) {p r q : ℕ}
    (hn : 5 ≤ n) (pr : p < r) (rq : r < q) (bound : q+1 < n)
    (hp : w p = w (p+1)) (hr : w r = w (r+1)) (hq : w q = w (q+1)) :
    M.cross (cutWord n w)-M.skips ≤ n-4 ∧
      (n-4 ≤ M.cross (cutWord n w)-M.skips →
      M.skips = 2 ∧ ∀ i, w (M.src i).val ≠ w (M.dst i).val) := by
  have len := length_le M
  have hc := cross_length M (cutWord n w)
  have hk : M.skips = n-M.length := rfl
  by_cases zero : M.skips = 0
  · have hz := zero_skip M (cutWord n w) zero
    constructor
    · omega
    · intro h
      omega
  by_cases one : M.skips = 1
  · have h1 := one_skip M w pr rq bound hp hr hq one
    constructor
    · omega
    · intro h
      omega
  constructor
  · omega
  · intro h
    exact ⟨by omega, (all_cross M (cutWord n w)).1 (by omega)⟩

omit [DecidableEq α] in
private theorem core_forced (M : Matching n) (w : ℕ → α) {p q : ℕ}
    (pq : p < q) (bound : q+1 < n) (hp : w p = w (p+1)) (hq : w q = w (q+1))
    (hk : M.skips = 2) (bad : ∀ i, w (M.src i).val ≠ w (M.dst i).val) :
    ∀ j, p ≤ j → j < q → w j ≠ w (j+2) := by
  change n-M.length = 2 at hk
  let ip : Fin M.length := ⟨p, by omega⟩
  let iq : Fin M.length := ⟨q-1, by omega⟩
  have big : (M.src ip).val = p+2 ∨ (M.dst ip).val = p+2 := by
    by_contra no
    have h := rank_bounds M.src ip
    have h' := rank_bounds M.dst ip
    have vp : ip.val = p := rfl
    exact bad ip (same_double w hp (by omega) (by omega))
  have small : (M.src iq).val = q-1 ∨ (M.dst iq).val = q-1 := by
    by_contra no
    have h := rank_bounds M.src iq
    have h' := rank_bounds M.dst iq
    have vq : iq.val = q-1 := rfl
    exact bad iq (same_double w hq (by omega) (by omega))
  intro j pj jq
  let ij : Fin M.length := ⟨j, by omega⟩
  have pj' : ip ≤ ij := pj
  have jq' : ij ≤ iq := by change j ≤ q-1; omega
  have s1 := offset_mono M.src pj'
  have s2 := offset_mono M.src jq'
  have t1 := offset_mono M.dst pj'
  have t2 := offset_mono M.dst jq'
  have lo := rank_bounds M.src ij
  have hi := rank_bounds M.dst ij
  have vp : ip.val = p := rfl
  have vq : iq.val = q-1 := rfl
  have vj : ij.val = j := rfl
  have alternatives : ((M.src ij).val = j ∧ (M.dst ij).val = j+2) ∨
      ((M.dst ij).val = j ∧ (M.src ij).val = j+2) := by
    dsimp only at s1 s2 t1 t2
    omega
  have different := bad ij
  rcases alternatives with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simpa [h₁,h₂] using different
  · simpa [h₁,h₂] using different.symm

private def coreMatching (n p q : ℕ) (hn : 2 ≤ n) : Matching n where
  length := n-2
  src := OrderEmbedding.ofStrictMono
    (fun i => ⟨if i.val < q then i.val else i.val+1, by have := i.isLt; split <;> omega⟩)
    (by
      intro i j hij
      have h : i.val < j.val := hij
      change (if i.val < q then i.val else i.val+1) < (if j.val < q then j.val else j.val+1)
      split <;> split <;> omega)
  dst := OrderEmbedding.ofStrictMono
    (fun i => ⟨if i.val < p then i.val+1 else i.val+2, by have := i.isLt; split <;> omega⟩)
    (by
      intro i j hij
      have h : i.val < j.val := hij
      change (if i.val < p then i.val+1 else i.val+2) < (if j.val < p then j.val+1 else j.val+2)
      split <;> split <;> omega)

/-- For a word with at least three adjacent repetitions, let p and q start
the first and last and let r be any intermediate repetition. Its gap is
n−4 exactly when letters at distance two differ throughout the intervening
part. All coordinates mentioned in the hypotheses and conclusion are < n. -/
theorem deficit_four_iff [Nontrivial α] (n : ℕ) (w : ℕ → α) {p r q : ℕ}
    (hn : 5 ≤ n) (pr : p < r) (rq : r < q) (bound : q+1 < n)
    (hp : w p = w (p+1)) (hr : w r = w (r+1)) (hq : w q = w (q+1))
    (before : ∀ i, i < p → w i ≠ w (i+1))
    (after : ∀ i, q < i → i+1 < n → w i ≠ w (i+1)) :
    hl (fun i : Fin n => w i.val) = n-4 ↔ ∀ i, p ≤ i → i < q → w i ≠ w (i+2) := by
  change hl (cutWord n w) = n-4 ↔ _
  rw [hl_eq_alignmentGap]
  obtain ⟨M, hM⟩ := exists_best_alignment (cutWord n w)
  have score := score_four M w hn pr rq bound hp hr hq
  constructor
  · intro eq
    obtain ⟨skip, allBad⟩ := score.2 (by omega)
    exact core_forced M w (by omega) bound hp hq skip allBad
  · intro core
    let W := coreMatching n p q (by omega)
    have diff : ∀ i, (cutWord n w) (W.src i) ≠ (cutWord n w) (W.dst i) := by
      intro i
      change w (if i.val < q then i.val else i.val+1) ≠
        w (if i.val < p then i.val+1 else i.val+2)
      by_cases h : i.val < p
      · simpa [h, show i.val < q by omega] using before i.val h
      · by_cases h' : i.val < q
        · simpa [h,h'] using core i.val (by omega) h'
        · have lim : i.val < n-2 := i.isLt
          simpa [h,h',Nat.add_assoc] using after (i.val+1) (by omega) (by omega)
    have count := (all_cross W (cutWord n w)).2 diff
    have len : W.length = n-2 := rfl
    have skip : W.skips = 2 := by change n-(n-2) = 2; omega
    have lower := score_le_alignmentGap W (cutWord n w)
    omega

/-- Starting positions of adjacent equal letters in the length-n word. -/
def repeatPositions (n : ℕ) (w : ℕ → α) : Finset ℕ :=
  (Finset.range (n-1)).filter (fun i => w i = w (i+1))

/-- Counting one first letter of each run, by discarding each position
which continues the previous letter. -/
def runCount (n : ℕ) (w : ℕ → α) : ℕ := n-(repeatPositions n w).card

/-- Exact replacement of the deficit-four conjecture, stated for every
word in its low-run-count regime, without choosing the repeated positions. -/
theorem deficit_four_by_runs [Nontrivial α] (n : ℕ) (w : ℕ → α) (hn : 5 ≤ n)
    (few : runCount n w ≤ n-3) :
    hl (fun i : Fin n => w i.val) = n-4 ↔
      ∀ p ∈ repeatPositions n w, ∀ q ∈ repeatPositions n w,
        ∀ j, p ≤ j → j < q → w j ≠ w (j+2) := by
  let s := repeatPositions n w
  change n - s.card ≤ n-3 at few
  have card : 3 ≤ s.card := by omega
  have nonempty : s.Nonempty := Finset.card_pos.mp (by omega)
  let p := s.min' nonempty
  let q := s.max' nonempty
  have hpm : p ∈ s := s.min'_mem nonempty
  have hqm : q ∈ s := s.max'_mem nonempty
  have left (j) (hj : j ∈ s) : p ≤ j := s.min'_le j hj
  have right (j) (hj : j ∈ s) : j ≤ q := s.le_max' j hj
  have nonSubset : ¬s ⊆ {p,q} := by
    intro sub
    have upper := Finset.card_le_card sub
    have cap := Finset.card_insert_le p ({q} : Finset ℕ)
    simp only [Finset.card_singleton] at cap
    omega
  obtain ⟨r, hr, nr⟩ := Finset.not_subset.mp nonSubset
  simp only [Finset.mem_insert, Finset.mem_singleton] at nr
  have pr : p < r := by have := left r hr; omega
  have rq : r < q := by have := right r hr; omega
  have mem (i) : i ∈ s ↔ i+1 < n ∧ w i = w (i+1) := by
    have h : i < n-1 ↔ i+1 < n := by omega
    simp only [s, repeatPositions, Finset.mem_filter, Finset.mem_range, h]
  have bound := ((mem q).1 hqm).1
  have before (i) (lt : i < p) : w i ≠ w (i+1) := by
    intro eq
    have hi : i ∈ s := (mem i).2 ⟨by omega, eq⟩
    have := left i hi
    omega
  have after (i) (lt : q < i) (hi : i+1 < n) : w i ≠ w (i+1) := by
    intro eq
    have := right i ((mem i).2 ⟨hi,eq⟩)
    omega
  rw [deficit_four_iff n w hn pr rq bound ((mem p).1 hpm).2 ((mem r).1 hr).2
      ((mem q).1 hqm).2 before after]
  constructor
  · intro all a ha b hb j aj jb
    exact all j ((left a ha).trans aj) (jb.trans_le (right b hb))
  · intro all
    exact all p hpm q hqm

#print axioms deficit_four_iff
#print axioms deficit_four_by_runs

end ThreeRunGap
