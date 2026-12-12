import OMAStatements.S_oeis_a392406

/-!
Termination of runs-resistance extensions, OEIS A392406.
The statement and definitions are due to @i-kacba in PR #110823.

Suppose a seed never reaches the stopping criterion. Look at the word t of
completed run lengths. Each new letter is the smallest positive integer that
changes the resistance of t. For a binary tail of t, track the word u of its
own completed run lengths. The next length can only be 1, 2 or 3. A finite
case split excludes the factor x122 in one parity for x different from 1.
This forces either long strings of single runs or a repetition of 2211.
Both contradict the required changes of resistance.
-/

namespace OMA.S_oeis_a392406

abbrev Word := List ℤ
abbrev R := runLengths
abbrev H := resistance

lemma hstep (s : Word) (h : 1 < s.length) : H s = 1 + H (R s) := by
  unfold H R
  rw [resistance, if_pos h]

lemma rsplit (s t : Word) (a : ℤ) (h : s.getLast? ≠ some a) :
    R (s ++ a :: t) = R s ++ R (a :: t) := by
  unfold R runLengths
  rw [List.splitBy_append_cons, List.map_append]
  intro x hx
  have hx' : s.getLast? = some x := hx
  simp [show x ≠ a from fun he => h (hx'.trans (by rw [he]))]

lemma rone (s : Word) (a : ℤ) (h : s.getLast? ≠ some a) :
    R (s ++ [a]) = R s ++ [1] := by
  rw [rsplit _ _ _ h]
  rfl

lemma rep_end (a : ℤ) (n : ℕ) :
    List.replicate (n+1) a = List.replicate n a ++ [a] := by
  rw [List.replicate_add, List.replicate_one]

lemma rrep (s : Word) (a : ℤ) (n : ℕ) (h : s.getLast? ≠ some a) :
    R (s ++ List.replicate (n+1) a) = R s ++ [(n : ℤ)+1] := by
  rw [List.replicate_succ, rsplit _ _ _ h, ← List.replicate_succ]
  congr 1
  unfold R runLengths
  rw [List.splitBy_of_isChain]
  · simp
  · simp
  · exact List.isChain_replicate_of_rel _ (by simp)

lemma tail_decomp (s : Word) (a : ℤ) :
    ∃ p : Word, ∃ k : ℕ, s = p ++ List.replicate k a ∧ p.getLast? ≠ some a := by
  induction s using List.reverseRecOn with
  | nil => exact ⟨[], 0, rfl, by simp⟩
  | append_singleton xs x ih =>
    by_cases hx : x = a
    · obtain ⟨p,k,hk,hp⟩ := ih
      exact ⟨p, k+1, by rw [hx, hk, rep_end, List.append_assoc], hp⟩
    · exact ⟨xs ++ [x], 0, by simp, by simp [hx]⟩

lemma last_split (s : Word) (h : s ≠ []) : ∃ p : Word, ∃ a : ℤ, s = p ++ [a] := by
  exact ⟨s.dropLast, s.getLast h, (List.dropLast_append_getLast h).symm⟩

lemma hsame (s : Word) (a b : ℤ)
    (ha : s.getLast? ≠ some a) (hb : s.getLast? ≠ some b) :
    H (s ++ [a]) = H (s ++ [b]) := by
  by_cases hs : s = []
  · subst s
    unfold H
    conv_lhs => rw [resistance]
    conv_rhs => rw [resistance]
    simp
  have h : 0 < s.length := List.length_pos_of_ne_nil hs
  rw [hstep (s ++ [a]) (by simp [h]), hstep (s ++ [b]) (by simp [h]),
    rone s a ha, rone s b hb]

/-- A run cannot keep growing without meeting the stopping criterion. -/
def Live (s : Word) := ∀ n : ℕ, ¬ stoppingCriterion (extend^[n] s)

lemma Live.next {s : Word} (h : Live s) : Live (s ++ [(H s : ℤ)]) := by
  intro n
  have ht := h (n+1)
  rw [Function.iterate_succ_apply] at ht
  exact ht

lemma Live.breaks {s : Word} (h : Live s) (x : ℤ) (hstart : (H s : ℤ) = x) :
    ∃ k : ℕ, (H (s ++ List.replicate (k+1) x) : ℤ) ≠ x := by
  obtain ⟨p,d,rfl,hp⟩ := tail_decomp s x
  by_contra! hall
  · have hrun (k : ℕ) : Live (p ++ List.replicate (d+k) x) := by
      induction k with
      | zero => exact h
      | succ k ih =>
        have he : (H (p ++ List.replicate (d+k) x) : ℤ) = x := by
          cases k with
          | zero => exact hstart
          | succ t => simpa only [List.append_assoc, ← List.replicate_add] using hall t
        have hnext := ih.next
        rwa [he, List.append_assoc, ← rep_end, Nat.add_assoc] at hnext
    obtain ⟨n,hn⟩ := exists_nat_gt ((R p).getLast?.getD 0)
    apply hrun (n+2) 0
    change stoppingCriterion (p ++ List.replicate (d+(n+2)) x)
    refine ⟨by simp; omega, ?_, ?_⟩
    · have he := hall (n+1)
      rw [List.append_assoc, ← List.replicate_add] at he
      rw [he, ← Nat.add_assoc, rep_end]
      simp
    · have hh : runLengths (p ++ List.replicate (d+(n+2)) x) = R p ++ [((d+n+1 : ℕ) : ℤ) + 1] := by
        rw [← Nat.add_assoc d (n+1) 1, ← Nat.add_assoc d n 1]
        exact rrep _ _ _ hp
      rw [hh]
      by_cases hnil : R p = []
      · simp [hnil]
      · obtain ⟨u,a,he⟩ := last_split (R p) hnil
        rw [he] at hn ⊢
        simp at hn
        exact Or.inr ⟨u,a,_, List.append_assoc _ _ _, by omega⟩

lemma Live.first {s : Word} (h : Live s) (x : ℤ) (hstart : (H s : ℤ) = x) :
    ∃ k : ℕ, Live (s ++ List.replicate (k+1) x) ∧
      (H (s ++ List.replicate (k+1) x) : ℤ) ≠ x ∧
      ∀ j : ℕ, j < k → (H (s ++ List.replicate (j+1) x) : ℤ) = x := by
  classical
  have hx := h.breaks x hstart
  let n := Nat.find hx
  have hmin (j : ℕ) (hj : j < n) : (H (s ++ List.replicate (j+1) x) : ℤ) = x :=
    not_not.mp (Nat.find_min hx hj)
  refine ⟨n, ?_, Nat.find_spec hx, hmin⟩
  suffices ∀ i ≤ n, Live (s ++ List.replicate (i+1) x) from this n le_rfl
  intro i hi
  induction i with
  | zero =>
    have hnext := h.next
    rw [hstart] at hnext
    exact hnext
  | succ i ih =>
    have hnext := (ih (by omega)).next
    rw [hmin i hi, List.append_assoc, ← rep_end] at hnext
    exact hnext

/-- A complete prefix of the first run lengths, just before the next run starts. -/
def Good (t : Word) : Prop :=
  ∃ s : Word, Live s ∧ 1 < s.length ∧ s.getLast? ≠ some (H s : ℤ) ∧ R s = t

lemma Good.next {t : Word} (g : Good t) :
    ∃ b : ℤ, 1 ≤ b ∧ Good (t ++ [b]) ∧ H t ≠ H (t ++ [b]) ∧
      ∀ a : ℤ, 1 ≤ a → a < b → H t = H (t ++ [a]) := by
  obtain ⟨s,hs,hlen,hl,rfl⟩ := g
  let x : ℤ := H s
  obtain ⟨k,hk,hne,hmin⟩ := hs.first x rfl
  have hv (i : ℕ) :
      H (s ++ List.replicate (i+1) x) = 1 + H (R s ++ [(i : ℤ)+1]) := by
    rw [hstep _ (by simp; omega), rrep _ _ _ hl]
  have hi : x = 1 + (H (R s) : ℤ) := by
    unfold x
    rw [hstep s hlen]
    push_cast
    rfl
  refine ⟨k+1, by omega, ⟨_,hk,by simp; omega,?_, rrep _ _ _ hl⟩, ?_, ?_⟩
  · rw [rep_end x k]
    simp [Ne.symm (by simpa [rep_end x k] using hne :
      (H (s ++ (List.replicate k x ++ [x])) : ℤ) ≠ x)]
  · rw [hv k] at hne
    omega
  · intro a ha hab
    have hh := hmin (a - 1).toNat (by omega)
    rw [hv, show ((a-1).toNat : ℤ) + 1 = a by omega] at hh
    omega

lemma Good.small {t : Word} (g : Good t)
    (h : t.getLast? = some 1 ∨ t.getLast? = some 2) :
    (Good (t ++ [1]) ∧ H t ≠ H (t ++ [1])) ∨
    (Good (t ++ [2]) ∧ H t ≠ H (t ++ [2]) ∧ H t = H (t ++ [1])) := by
  obtain ⟨b,hb,hg,hn,hm⟩ := g.next
  rcases eq_or_ne b 1 with rfl|h1
  · exact Or.inl ⟨hg,hn⟩
  rcases eq_or_ne b 2 with rfl|h2
  · exact Or.inr ⟨hg,hn,hm 1 le_rfl (by decide)⟩
  exfalso
  apply hn
  rcases h with h|h
  · exact (hm 2 (by decide) (by omega)).trans (hsame t 2 b (by simp [h]) (by simp [h, Ne.symm h1]))
  · exact (hm 1 le_rfl (by omega)).trans (hsame t 1 b (by simp [h]) (by simp [h, Ne.symm h2]))

/-- At the second level, n+1 copies of b have already been written after u. -/
def Tick (b : ℤ) (u : Word) (n : ℕ) :=
  ∃ t : Word, 0 < t.length ∧ t.getLast? ≠ some b ∧ R t = u ∧
    Good (t ++ List.replicate (n+1) b)

/-- The state at the start of a new binary run with symbol b. -/
def Mark (b : ℤ) (u : Word) := H u ≠ H (u ++ [1]) ∧ Tick b u 0

lemma hrep_step {t : Word} (ht : 0 < t.length) {b : ℤ} (hb : t.getLast? ≠ some b) (n : ℕ) :
    H (t ++ List.replicate (n+1) b) = 1 + H (R t ++ [(n : ℤ)+1]) := by
  rw [hstep _ (by simp; omega), rrep t b n hb]

lemma hnew {t : Word} (ht : 1 < t.length) {b : ℤ} (hb : t.getLast? ≠ some b) :
    H t = H (t ++ [b]) ↔ H (R t) = H (R t ++ [1]) := by
  rw [hstep t ht, hstep (t ++ [b]) (by simp; omega), rone _ _ hb, add_right_inj]

lemma Tick.step {b c : ℤ} {u : Word} {n : ℕ} (g : Tick b u n)
    (hbc : b = 1 ∧ c = 2 ∨ b = 2 ∧ c = 1) :
    (Mark c (u ++ [(n : ℤ)+1]) ∧ (b = 1 → H (u ++ [(n : ℤ)+1]) = H (u ++ [(n : ℤ)+2]))) ∨
    (Tick b u (n+1) ∧ H (u ++ [(n : ℤ)+1]) ≠ H (u ++ [(n : ℤ)+2]) ∧
      (b = 2 → H (u ++ [(n : ℤ)+1]) = H ((u ++ [(n : ℤ)+1]) ++ [1]))) := by
  obtain ⟨t,ht,hb,rfl,hg⟩ := g
  let s := t ++ List.replicate (n+1) b
  have hs : 1 < s.length := by simp [s]; omega
  have hl : s.getLast? = some b := by simp [s,rep_end]
  have hc : s.getLast? ≠ some c := by simp [hl, show b ≠ c by omega]
  have he : R s = R t ++ [(n : ℤ)+1] := rrep t b n hb
  have ia : H s = H (s ++ [b]) ↔ H (R t ++ [(n : ℤ)+1]) = H (R t ++ [(n : ℤ)+2]) := by
    unfold s
    rw [List.append_assoc, ← rep_end, hrep_step ht hb, hrep_step ht hb, add_right_inj]
    norm_num
    ring_nf
  have ib := hnew hs hc
  rw [he] at ib
  have hA : (Good (s ++ [c]) ∧ H s ≠ H (s ++ [c]) ∧ (b = 1 → H s = H (s ++ [b]))) ∨
      (Good (s ++ [b]) ∧ H s ≠ H (s ++ [b]) ∧ (b = 2 → H s = H (s ++ [c]))) := by
    have hx := hg.small (by change s.getLast? = some 1 ∨ s.getLast? = some 2; rw [hl]; simp only [Option.some.injEq]; omega)
    change (Good (s ++ [1]) ∧ H s ≠ H (s ++ [1])) ∨
      (Good (s ++ [2]) ∧ H s ≠ H (s ++ [2]) ∧ H s = H (s ++ [1])) at hx
    rcases hbc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> tauto
  rcases hA with ⟨g1,h1,h2⟩|⟨g1,h1,h2⟩
  · exact Or.inl ⟨⟨ib.not.mp h1, s,by omega,hc,he,g1⟩, fun h => ia.mp (h2 h)⟩
  · have hnext : Good (t ++ List.replicate (n+1+1) b) := by
      rw [rep_end b (n+1), ← List.append_assoc]
      exact g1
    exact Or.inr ⟨⟨t,ht,hb,rfl,hnext⟩,ia.not.mp h1,fun h => ib.mp (h2 h)⟩

lemma corner {u : Word} (a b : ℤ) (hd : H (u ++ [a]) ≠ H (u ++ [b])) :
    u.getLast? = some a ∨ u.getLast? = some b :=
  or_iff_not_imp_left.mpr fun ha => by_contra fun hb => hd (hsame u a b ha hb)

lemma corner2 {u : Word}
    (h : H (u ++ [1]) ≠ H (u ++ [2])) (k : H (u ++ [2]) ≠ H (u ++ [3])) :
    u.getLast? = some 2 := by
  have h1 := corner _ _ h
  have h2 := corner _ _ k
  grind

lemma Tick.final {u : Word} {b c : ℤ} (g : Tick b u 2) (hu : u.getLast? = some 2)
    (hbc : b = 1 ∧ c = 2 ∨ b = 2 ∧ c = 1) : Mark c (u ++ [3]) := by
  have hs := g.step hbc
  norm_num at hs
  rcases hs with h|h
  · exact h.1
  · exact False.elim (h.2.1 (hsame _ _ _ (by simp [hu]) (by simp [hu])))

/-- When b is 1, continuing has priority over switching. -/
lemma Mark.one {u : Word} (g : Mark 1 u) :
    Mark 2 (u ++ [1]) ∨
    (Mark 2 (u ++ [2]) ∧ u.getLast? = some 1 ∧ H (u ++ [1]) ≠ H (u ++ [2])) ∨
    (Mark 2 (u ++ [3]) ∧ u.getLast? = some 2 ∧ H (u ++ [1]) ≠ H (u ++ [2])) := by
  have ha := g.2.step (c := 2) (by decide)
  norm_num at ha
  rcases ha with h|⟨g1,h1⟩
  · exact Or.inl h.1
  have hb := g1.step (c := 2) (by decide)
  norm_num at hb
  rcases hb with ⟨g2,h2⟩|⟨g2,h2⟩
  · refine Or.inr (Or.inl ⟨g2,?_,h1⟩)
    rcases corner _ _ h1 with h|h
    · exact h
    · exact False.elim (h1 ((hsame u 1 3 (by simp [h]) (by simp [h])).trans h2.symm))
  · have h := corner2 h1 h2
    exact Or.inr (Or.inr ⟨g2.final h (by decide),h,h1⟩)

/-- When b is 2, switching has priority over continuing. -/
lemma Mark.two {u : Word} (g : Mark 2 u) :
    Mark 1 (u ++ [1]) ∨
    (Mark 1 (u ++ [2]) ∧ H (u ++ [1]) ≠ H (u ++ [2])) ∨
    (Mark 1 (u ++ [3]) ∧ u.getLast? = some 2 ∧ H (u ++ [1]) ≠ H (u ++ [2])) := by
  have ha := g.2.step (c := 1) (by decide)
  norm_num at ha
  rcases ha with h|⟨g1,h1,_⟩
  · exact Or.inl h
  have hb := g1.step (c := 1) (by decide)
  norm_num at hb
  rcases hb with h|⟨g2,h2,_⟩
  · exact Or.inr (Or.inl ⟨h,h1⟩)
  have h := corner2 h1 h2
  exact Or.inr (Or.inr ⟨g2.final h (by decide),h,h1⟩)

lemma Mark.afterOne {p : Word} (g : Mark 1 (p ++ [1])) :
    Mark 2 (p ++ [1,1]) ∨
    (Mark 2 (p ++ [1,2]) ∧ H (p ++ [1,1]) ≠ H (p ++ [1,2])) := by
  rcases g.one with h|⟨h,_,hn⟩|⟨_,h,_⟩
  · left; simpa using h
  · right; simpa using And.intro h hn
  · simp at h

lemma Mark.afterTwo {p : Word} (g : Mark 1 (p ++ [2])) :
    Mark 2 (p ++ [2,1]) ∨
    (Mark 2 (p ++ [2,3]) ∧ H (p ++ [2,1]) ≠ H (p ++ [2,2])) := by
  rcases g.one with h|⟨_,h,_⟩|⟨h,_,hn⟩
  · left; simpa using h
  · simp at h
  · right; simpa using And.intro h hn

lemma Mark.bOne {p : Word} (g : Mark 2 (p ++ [1])) :
    Mark 1 (p ++ [1,1]) ∨
    (Mark 1 (p ++ [1,2]) ∧ H (p ++ [1,1]) ≠ H (p ++ [1,2])) := by
  rcases g.two with h|⟨h,hn⟩|⟨_,h,_⟩
  · left; simpa using h
  · right; simpa using And.intro h hn
  · simp at h

lemma Mark.bThree {p : Word} (g : Mark 2 (p ++ [3])) :
    Mark 1 (p ++ [3,1]) := by
  rcases g.two with h|⟨_,hn⟩|⟨_,h,_⟩
  · simpa using h
  · exact False.elim (hn (hsame _ _ _ (by simp) (by simp)))
  · simp at h

/-- The two suffixes have equal resistance in every left context. -/
def Same (u v : Word) := ∀ p : Word, H (p ++ u) = H (p ++ v)

lemma peel (s : Word) (x y z : ℤ) (t v : Word) (hx : x ≠ y ∧ x ≠ z)
    (h : Same (R (y :: t)) (R (z :: v))) :
    Same (s ++ [x] ++ y :: t) (s ++ [x] ++ z :: v) := by
  intro p
  simp only [← List.append_assoc]
  rw [hstep (p ++ s ++ [x] ++ y :: t) (by simp; omega),
    hstep (p ++ s ++ [x] ++ z :: v) (by simp; omega),
    rsplit _ t y (by simp [hx.1]), rsplit _ v z (by simp [hx.2]), h]

lemma noMark (u : Word) {b : ℤ} {p : Word} (h : Same u (u ++ [1]))
    (g : Mark b (p ++ u)) : False := g.1 (by rw [List.append_assoc]; exact h p)

lemma Mark.bLast {p : Word} (g : Mark 2 (p ++ [2])) :
    Mark 1 (p ++ [2,1]) ∨ Mark 1 (p ++ [2,2]) ∨ Mark 1 (p ++ [2,3]) := by
  rcases g.two with h|⟨h,_⟩|⟨h,_,_⟩
  · left; simpa using h
  · right; left; simpa using h
  · right; right; simpa using h

lemma Mark.afterThree {p : Word} (g : Mark 1 (p ++ [3])) :
    Mark 2 (p ++ [3,1]) := by
  rcases g.one with h|⟨_,h,_⟩|⟨_,h,_⟩
  · simpa using h
  · simp at h
  · simp at h

/-- The block lemmas exclude x122 by tracing all continuations back from fifteen terminal suffixes. -/
lemma block1221121 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 1 (p ++ [x,1,2,2,1,1,2,1])) : False := by
  rw [show p ++ [x,1,2,2,1,1,2,1] = p ++ [x,1,2,2,1,1,2] ++ [1] by simp] at g
  rcases g.afterOne with g|⟨g,_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,1,2,1,1] (p := p) (peel [] x 1 1 [2,2,1,1,2,1,1] [2,2,1,1,2,1,1,1] ⟨hx,hx⟩ (peel [] 1 2 2 [2,1,2] [2,1,3] (by decide) (fun _ => rfl))) g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,1,2,1,2] (p := p) (peel [] x 1 1 [2,2,1,1,2,1,2] [2,2,1,1,2,1,2,1] ⟨hx,hx⟩ (peel [] 1 2 2 [2,1,1,1] [2,1,1,1,1] (by decide) (peel [] 2 3 4 [] [] (by decide) (fun _ => rfl)))) g

lemma block122112211 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 1 (p ++ [x,1,2,2,1,1,2,2,1,1])) : False := by
  rw [show p ++ [x,1,2,2,1,1,2,2,1,1] = p ++ [x,1,2,2,1,1,2,2,1] ++ [1] by simp] at g
  rcases g.afterOne with g|⟨g,_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,1,2,2,1,1,1] (p := p) (peel [] x 1 1 [2,2,1,1,2,2,1,1,1] [2,2,1,1,2,2,1,1,1,1] ⟨hx,hx⟩ (peel [] 1 2 2 [2,2,3] [2,2,4] (by decide) (fun _ => rfl))) g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,1,2,2,1,1,2] (p := p) (peel [] x 1 1 [2,2,1,1,2,2,1,1,2] [2,2,1,1,2,2,1,1,2,1] ⟨hx,hx⟩ (peel [] 1 2 2 [2,2,2,1] [2,2,2,1,1] (by decide) (peel [] 4 1 2 [] [] (by decide) (fun _ => rfl)))) g

lemma block1221122121 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 2 (p ++ [x,1,2,2,1,1,2,2,1,2,1])) : False := by
  rw [show p ++ [x,1,2,2,1,1,2,2,1,2,1] = p ++ [x,1,2,2,1,1,2,2,1,2] ++ [1] by simp] at g
  rcases g.bOne with g|⟨g,_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,1,2,2,1,2,1,1] (p := p) (peel [] x 1 1 [2,2,1,1,2,2,1,2,1,1] [2,2,1,1,2,2,1,2,1,1,1] ⟨hx,hx⟩ (peel [] 1 2 2 [2,2,1,1,2] [2,2,1,1,3] (by decide) (fun _ => rfl))) g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,1,2,2,1,2,1,2] (p := p) (peel [] x 1 1 [2,2,1,1,2,2,1,2,1,2] [2,2,1,1,2,2,1,2,1,2,1] ⟨hx,hx⟩ (peel [] 1 2 2 [2,2,1,1,1,1] [2,2,1,1,1,1,1] (by decide) (peel [] 3 4 5 [] [] (by decide) (fun _ => rfl)))) g

lemma block12211221231 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 1 (p ++ [x,1,2,2,1,1,2,2,1,2,3,1])) : False := by
  rw [show p ++ [x,1,2,2,1,1,2,2,1,2,3,1] = p ++ [x,1,2,2,1,1,2,2,1,2,3] ++ [1] by simp] at g
  rcases g.afterOne with g|⟨g,_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,1,2,2,1,2,3,1,1] (p := p) (peel [] x 1 1 [2,2,1,1,2,2,1,2,3,1,1] [2,2,1,1,2,2,1,2,3,1,1,1] ⟨hx,hx⟩ (peel [] 1 2 2 [2,2,1,1,1,2] [2,2,1,1,1,3] (by decide) (fun _ => rfl))) g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,1,2,2,1,2,3,1,2] (p := p) (peel [] x 1 1 [2,2,1,1,2,2,1,2,3,1,2] [2,2,1,1,2,2,1,2,3,1,2,1] ⟨hx,hx⟩ (peel [] 1 2 2 [2,2,1,1,1,1,1] [2,2,1,1,1,1,1,1] (by decide) (peel [] 3 5 6 [] [] (by decide) (fun _ => rfl)))) g

lemma block1221122123 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 2 (p ++ [x,1,2,2,1,1,2,2,1,2,3])) : False := by
  rw [show p ++ [x,1,2,2,1,1,2,2,1,2,3] = p ++ [x,1,2,2,1,1,2,2,1,2] ++ [3] by simp] at g
  rcases g.bThree with g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block12211221231 hx g

lemma block122112212 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 1 (p ++ [x,1,2,2,1,1,2,2,1,2])) : False := by
  rw [show p ++ [x,1,2,2,1,1,2,2,1,2] = p ++ [x,1,2,2,1,1,2,2,1] ++ [2] by simp] at g
  rcases g.afterTwo with g|⟨g,_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block1221122121 hx g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block1221122123 hx g

lemma block12211221 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 2 (p ++ [x,1,2,2,1,1,2,2,1])) : False := by
  rw [show p ++ [x,1,2,2,1,1,2,2,1] = p ++ [x,1,2,2,1,1,2,2] ++ [1] by simp] at g
  rcases g.bOne with g|⟨g,_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block122112211 hx g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block122112212 hx g

lemma block1221122 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 1 (p ++ [x,1,2,2,1,1,2,2])) : False := by
  rw [show p ++ [x,1,2,2,1,1,2,2] = p ++ [x,1,2,2,1,1,2] ++ [2] by simp] at g
  rcases g.afterTwo with g|⟨g,_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block12211221 hx g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,1,2,2,3] (p := p) (peel [] x 1 1 [2,2,1,1,2,2,3] [2,2,1,1,2,2,3,1] ⟨hx,hx⟩ (peel [] 1 2 2 [2,2,1] [2,2,1,1] (by decide) (peel [] 3 1 2 [] [] (by decide) (fun _ => rfl)))) g

lemma block12211231 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 2 (p ++ [x,1,2,2,1,1,2,3,1])) : False := by
  rw [show p ++ [x,1,2,2,1,1,2,3,1] = p ++ [x,1,2,2,1,1,2,3] ++ [1] by simp] at g
  rcases g.bOne with g|⟨g,_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,1,2,3,1,1] (p := p) (peel [] x 1 1 [2,2,1,1,2,3,1,1] [2,2,1,1,2,3,1,1,1] ⟨hx,hx⟩ (peel [] 1 2 2 [2,1,1,2] [2,1,1,3] (by decide) (fun _ => rfl))) g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,1,2,3,1,2] (p := p) (peel [] x 1 1 [2,2,1,1,2,3,1,2] [2,2,1,1,2,3,1,2,1] ⟨hx,hx⟩ (peel [] 1 2 2 [2,1,1,1,1] [2,1,1,1,1,1] (by decide) (peel [] 2 4 5 [] [] (by decide) (fun _ => rfl)))) g

lemma block1221123 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 1 (p ++ [x,1,2,2,1,1,2,3])) : False := by
  rw [show p ++ [x,1,2,2,1,1,2,3] = p ++ [x,1,2,2,1,1,2] ++ [3] by simp] at g
  rcases g.afterThree with g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block12211231 hx g

lemma block122112 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 2 (p ++ [x,1,2,2,1,1,2])) : False := by
  rw [show p ++ [x,1,2,2,1,1,2] = p ++ [x,1,2,2,1,1] ++ [2] by simp] at g
  rcases g.bLast with g|g|g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block1221121 hx g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block1221122 hx g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block1221123 hx g

lemma block12211 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 1 (p ++ [x,1,2,2,1,1])) : False := by
  rw [show p ++ [x,1,2,2,1,1] = p ++ [x,1,2,2,1] ++ [1] by simp] at g
  rcases g.afterOne with g|⟨g,_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,1,1] (p := p) (peel [] x 1 1 [2,2,1,1,1] [2,2,1,1,1,1] ⟨hx,hx⟩ (peel [] 1 2 2 [3] [4] (by decide) (fun _ => rfl))) g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block122112 hx g

lemma block1221 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 2 (p ++ [x,1,2,2,1])) : False := by
  rw [show p ++ [x,1,2,2,1] = p ++ [x,1,2,2] ++ [1] by simp] at g
  rcases g.bOne with g|⟨g,_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block12211 hx g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,1,2] (p := p) (peel [] x 1 1 [2,2,1,2] [2,2,1,2,1] ⟨hx,hx⟩ (peel [] 1 2 2 [1,1] [1,1,1] (by decide) (peel [] 1 2 3 [] [] (by decide) (fun _ => rfl)))) g

lemma block12231 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 1 (p ++ [x,1,2,2,3,1])) : False := by
  rw [show p ++ [x,1,2,2,3,1] = p ++ [x,1,2,2,3] ++ [1] by simp] at g
  rcases g.afterOne with g|⟨g,_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,3,1,1] (p := p) (peel [] x 1 1 [2,2,3,1,1] [2,2,3,1,1,1] ⟨hx,hx⟩ (peel [] 1 2 2 [1,2] [1,3] (by decide) (fun _ => rfl))) g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact noMark [x,1,2,2,3,1,2] (p := p) (peel [] x 1 1 [2,2,3,1,2] [2,2,3,1,2,1] ⟨hx,hx⟩ (peel [] 1 2 2 [1,1,1] [1,1,1,1] (by decide) (peel [] 1 3 4 [] [] (by decide) (fun _ => rfl)))) g

lemma block1223 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 2 (p ++ [x,1,2,2,3])) : False := by
  rw [show p ++ [x,1,2,2,3] = p ++ [x,1,2,2] ++ [3] by simp] at g
  rcases g.bThree with g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block12231 hx g

lemma block122 {p : Word} {x : ℤ} (hx : x ≠ 1)
    (g : Mark 1 (p ++ [x,1,2,2])) : False := by
  rw [show p ++ [x,1,2,2] = p ++ [x,1,2] ++ [2] by simp] at g
  rcases g.afterTwo with g|⟨g,_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block1221 hx g
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at g
    exact block1223 hx g

lemma eventual_same (s : Word) (a : ℤ) :
    ∃ N : ℕ, ∀ n ≥ N, H (s ++ List.replicate n a) = H (s ++ List.replicate (n+1) a) := by
  obtain ⟨p,k,rfl,hp⟩ := tail_decomp s a
  obtain ⟨j,hj⟩ := exists_nat_gt ((R p).getLast?.getD 0)
  have hlarge (u : ℤ) (hu : j < u) : (R p).getLast? ≠ some u := by
    intro h
    rw [h] at hj
    change u < (j : ℤ) at hj
    omega
  refine ⟨j+2, ?_⟩
  rintro (_|n) hn
  · omega
  rw [List.append_assoc, List.append_assoc p, ← List.replicate_add, ← List.replicate_add,
    ← Nat.add_assoc k (n+1) 1, ← Nat.add_assoc k n 1]
  rw [hstep _ (by simp; omega), hstep (p ++ List.replicate _ a) (by simp; omega),
    rrep _ _ _ hp, rrep _ _ _ hp]
  congr 1
  apply hsame <;> apply hlarge <;> omega

lemma noX11 {b x : ℤ} {p : Word} (hx : x ≠ 1) (hp : p.getLast? ≠ some x)
    (h : Mark b (p ++ [x,1,1])) : False := by
  apply h.1
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hstep (p ++ [x,1,1]) (by simp), hstep (p ++ [x,1,1,1]) (by simp),
    rsplit p _ _ hp, rsplit p _ _ hp, add_right_inj]
  have h2 : R [x,1,1] = [1,2] := by
    change R ([x] ++ [1,1]) = _
    rw [rsplit [x] _ _ (by simp [hx])]
    rfl
  have h3 : R [x,1,1,1] = [1,3] := by
    change R ([x] ++ [1,1,1]) = _
    rw [rsplit [x] _ _ (by simp [hx])]
    rfl
  rw [h2,h3]
  have h0 := hsame (R p ++ [1]) 2 3 (by simp) (by simp)
  rw [List.append_assoc, List.append_assoc] at h0
  exact h0

lemma no22111 {b : ℤ} {p : Word} (hp : p.getLast? ≠ some 2)
    (h : Mark b (p ++ [2,2,1,1,1])) : False := by
  apply h.1
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hstep (p ++ [2,2,1,1,1]) (by simp), hstep (p ++ [2,2,1,1,1,1]) (by simp),
    rsplit p _ _ hp, rsplit p _ _ hp, add_right_inj]
  change H (R p ++ [2,3]) = H (R p ++ [2,4])
  have h0 := hsame (R p ++ [2]) 3 4 (by simp) (by simp)
  rw [List.append_assoc, List.append_assoc] at h0
  exact h0

lemma Mark.nonone {b : ℤ} {u : Word} (g : Mark b u)
    (hlen : 1 < u.length) (hl : u.getLast? ≠ some 1) :
    H (R u) ≠ H (R u ++ [1]) := (hnew hlen hl).not.mp g.1

/-- The final nonunit entry is isolated and may have a single 1 after it. -/
def Clean (u : Word) := Mark 1 u ∧
  ∃ (p : Word) (x : ℤ), x ≠ 1 ∧ p.getLast? ≠ some x ∧
    (u = p ++ [x] ∨ u = p ++ [x,1])

lemma Clean.next {u : Word} (c : Clean u) :
    ∃ v : Word, Clean v ∧ R v = R u ++ [1,1] ∧
      (1 < u.length → H (R u) ≠ H (R u ++ [1]) ∨ H (R u ++ [1]) ≠ H (R u ++ [1,1])) ∧
      1 < v.length := by
  obtain ⟨g,p,x,hx,hp,rfl|rfl⟩ := c
  · have hdiff : 1 < (p ++ [x]).length → H (R (p ++ [x])) ≠ H (R (p ++ [x]) ++ [1]) :=
      fun h => g.nonone h (by simp [hx])
    rcases g.one with h|⟨_,h,_⟩|⟨h,hl,_⟩
    · rcases h.bOne with hh|⟨hh,_⟩
      · exact False.elim (noX11 hx hp (by simpa using hh : Mark 1 (p ++ [x,1,1])))
      refine ⟨_,⟨hh,p ++ [x] ++ [1],2,by decide,by simp,Or.inl (by simp)⟩,
        ?_,fun hn => Or.inl (hdiff hn), by simp⟩
      rw [rsplit (p ++ [x]) _ _ (by simp [hx])]
      rfl
    · simp [hx] at h
    · simp at hl
      subst x
      refine ⟨_, ⟨h.bThree,p ++ [2],3,by decide,by simp,Or.inr rfl⟩,
        ?_,fun hn => Or.inl (hdiff hn),by simp⟩
      rw [rsplit (p ++ [2]) _ _ (by simp)]
      rfl
  · rw [show p ++ [x,1] = p ++ [x] ++ [1] by simp] at g
    rcases g.afterOne with h|⟨h,_⟩
    · exact False.elim (noX11 hx hp (by simpa using h : Mark 2 (p ++ [x,1,1])))
    let t := p ++ [x,1]
    have hs : Mark 2 (t ++ [2]) := by simpa [t] using h
    have hdiff : H (R t ++ [1]) ≠ H (R t ++ [1,1]) := by
      have d := hs.nonone (by simp [t]) (by simp)
      rw [rone t _ (by simp [t])] at d
      simpa using d
    rcases hs.bLast with hh|hh|hh
    · refine ⟨_,⟨hh,t,2,by decide,by simp [t],Or.inr rfl⟩,?_, fun _ => Or.inr hdiff,by simp⟩
      rw [rsplit t _ _ (by simp [t])]
      rfl
    · exact False.elim (block122 hx (by simpa [t] using hh : Mark 1 (p ++ [x,1,2,2])))
    · refine ⟨_,⟨hh,t ++ [2],3,by decide,by simp,Or.inl (by simp)⟩,
        ?_, fun _ => Or.inr hdiff,by simp⟩
      rw [rsplit t _ _ (by simp [t])]
      rfl

lemma noClean {u : Word} (c : Clean u) : False := by
  obtain ⟨s,cs,_,_,hs⟩ := c.next
  have grow (n : ℕ) :
      ∃ v : Word, Clean v ∧ 1 < v.length ∧ R v = R s ++ List.replicate (2*n) 1 := by
    induction n with
    | zero => exact ⟨s,cs,hs,by simp⟩
    | succ n ih =>
      obtain ⟨w,cw,_,hw⟩ := ih
      obtain ⟨v,cv,hv,_,hl⟩ := cw.next
      refine ⟨v,cv,hl,?_⟩
      rw [hv,hw,Nat.mul_succ,List.replicate_add,List.append_assoc]
      rfl
  obtain ⟨n,h⟩ := eventual_same (R s) 1
  obtain ⟨v,cv,hl,hv⟩ := grow n
  obtain ⟨_,_,_,hn,_⟩ := cv.next
  have h₁ := h (2*n) (by omega)
  have h₂ := h (2*n+1) (by omega)
  rw [rep_end 1 (2*n+1), rep_end 1 (2*n), ← List.append_assoc] at h₂
  rw [rep_end 1 (2*n), ← List.append_assoc] at h₁
  rw [hv] at hn
  rcases hn hl with h'|h'
  · exact h' h₁
  · apply h'
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₂

/-- Ruling out isolated nonunit entries leaves pairs of equal lengths. -/
def Double (p : Word) := p.getLast? = some 1 ∧ Mark 1 (p ++ [2,2])

lemma Mark.pair {u : Word} (g : Mark 1 u) :
    (Mark 2 (u ++ [1]) ∧ Mark 1 (u ++ [1,1])) ∨
    (Double u ∧ H (u ++ [1]) ≠ H (u ++ [2])) := by
  rcases g.one with h|⟨h,hl,hd⟩|⟨h,hl,_⟩
  · rcases h.bOne with hh|⟨hh,_⟩
    · exact Or.inl ⟨h,hh⟩
    · exact False.elim (noClean ⟨hh,u ++ [1],2,by decide,by simp,Or.inl (by simp)⟩)
  · rcases h.bLast with hh|hh|hh
    · exact False.elim (noClean ⟨hh,u,2,by decide,by simp [hl],Or.inr rfl⟩)
    · exact Or.inr ⟨⟨hl,hh⟩,hd⟩
    · exact False.elim (noClean ⟨hh,u ++ [2],3,by decide,by simp,Or.inl (by simp)⟩)
  · exact False.elim (noClean ⟨h.bThree,u,3,by decide,by simp [hl],Or.inr rfl⟩)

lemma Double.next {p : Word} (g : Double p) :
    ∃ q : Word, Double q ∧ R q = R p ++ [2,2] ∧
      H (R p ++ [2,3]) ≠ H (R p ++ [2,2,1]) := by
  have hp : p.getLast? ≠ some 2 := by simp [g.1]
  rcases g.2.pair with ⟨_,h⟩|⟨h,_⟩
  · rcases h.pair with ⟨h1,_⟩|⟨h2,hd⟩
    · exact False.elim (no22111 hp (by simpa using h1 : Mark 2 (p ++ [2,2,1,1,1])))
    · refine ⟨_,h2,?_,?_⟩
      · simp only [List.append_assoc,List.cons_append,List.nil_append]
        rw [rsplit p [2,1,1] 2 hp]
        rfl
      · simp only [List.append_assoc, List.cons_append, List.nil_append] at hd
        rw [hstep (p ++ [2,2,1,1,1]) (by simp), hstep (p ++ [2,2,1,1,2]) (by simp),
          rsplit p _ _ hp, rsplit p _ _ hp] at hd
        intro he
        exact hd (congrArg (1 + ·) he)
  · have hl := h.1
    simp at hl

lemma long_two (v : Word) :
    ∃ m : ℕ, H (v ++ List.replicate (2*m) 2 ++ [2,3]) =
      H (v ++ List.replicate (2*m) 2 ++ [2,2,1]) := by
  obtain ⟨w,k,rfl,hw⟩ := tail_decomp v 2
  obtain ⟨m,hm⟩ := exists_nat_gt ((R w).getLast?.getD 0)
  have hlarge (u : ℤ) (hu : m < u) : (R w).getLast? ≠ some u := by
    intro h
    rw [h] at hm
    change u < (m : ℤ) at hm
    omega
  refine ⟨m+1,?_⟩
  let n := k + 2 * (m+1)
  have h1 : w ++ List.replicate k 2 ++ List.replicate (2*(m+1)) 2 ++ [2,3] =
      w ++ List.replicate (n+1) 2 ++ [3] := by
    rw [List.append_assoc w, ← List.replicate_add, rep_end 2 n]
    simp [n]
  have h2 : w ++ List.replicate k 2 ++ List.replicate (2*(m+1)) 2 ++ [2,2,1] =
      w ++ List.replicate (n+1+1) 2 ++ [1] := by
    rw [List.append_assoc w, ← List.replicate_add, rep_end 2 (n+1), rep_end 2 n]
    simp [n]
  rw [h1,h2,hstep (w ++ List.replicate (n+1) 2 ++ [3]) (by simp; omega),
    hstep (w ++ List.replicate (n+1+1) 2 ++ [1]) (by simp; omega),
    rone _ 3 (by simp [rep_end]), rone _ 1 (by simp [rep_end]),
    rrep w _ _ hw, rrep w _ _ hw, add_right_inj, List.append_assoc, List.append_assoc]
  have hn1 : (n : ℤ)+1 ≠ 1 := by unfold n; omega
  have hn2 : ((n+1 : ℕ) : ℤ)+1 ≠ 1 := by omega
  have aux (a : ℤ) (ha : (m : ℤ) < a) (hb : a ≠ 1) :
      H (R w ++ [a,1]) = 1 + H (R (R w) ++ [1,1]) := by
    rw [hstep _ (by simp), rsplit _ _ _ (hlarge a ha)]
    change 1 + H (R (R w) ++ R ([a] ++ [1])) = _
    rw [rone [a] _ (by simp [hb])]
    rfl
  exact (aux _ (by unfold n; omega) hn1).trans (aux _ (by unfold n; omega) hn2).symm

lemma noDouble {p : Word} (h : Double p) : False := by
  have grow (n : ℕ) : ∃ q : Word, Double q ∧ R q = R p ++ List.replicate (2*n) 2 := by
    induction n with
    | zero => exact ⟨p,h,by simp⟩
    | succ n ih =>
      obtain ⟨r,hr,e⟩ := ih
      obtain ⟨q,hq,hqr,_⟩ := hr.next
      refine ⟨q,hq,?_⟩
      rw [hqr,e,Nat.mul_succ,List.replicate_add,List.append_assoc]
      rfl
  obtain ⟨m,he⟩ := long_two (R p)
  obtain ⟨q,hq,e⟩ := grow m
  obtain ⟨_,_,_,hneq⟩ := hq.next
  rw [e] at hneq
  exact hneq he

lemma noMarkOne {s : Word} (h : Mark 1 s) : False := by
  have grow (n : ℕ) : Mark 1 (s ++ List.replicate (2*n) 1) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rcases ih.pair with ⟨_,hh⟩|⟨hh,_⟩
      · rw [Nat.mul_succ,List.replicate_add,← List.append_assoc]
        exact hh
      · exact False.elim (noDouble hh)
  obtain ⟨n,hn⟩ := eventual_same s 1
  apply (grow n).1
  have e := hn (2*n) (by omega)
  rwa [rep_end, ← List.append_assoc] at e

lemma noMarkTwo {s : Word} (h : Mark 2 s) : False := by
  rcases h.two with h|⟨h,_⟩|⟨h,_⟩ <;> exact noMarkOne h

lemma noFixed {x : ℤ}
    (step : ∀ t : Word, Good t → 1 < t.length → t.getLast? = some x →
      Good (t ++ [x]) ∧ H t ≠ H (t ++ [x]))
    {s : Word} (g : Good s) (hs : 1 < s.length) (hl : s.getLast? = some x) : False := by
  have grow (n : ℕ) : Good (s ++ List.replicate n x) ∧
      (s ++ List.replicate n x).getLast? = some x := by
    induction n with
    | zero => simpa using And.intro g hl
    | succ n ih =>
      rw [rep_end, ← List.append_assoc]
      exact ⟨(step _ ih.1 (by simp; omega) ih.2).1,by simp⟩
  obtain ⟨n,hn⟩ := eventual_same s x
  have he := hn n le_rfl
  rw [rep_end,← List.append_assoc] at he
  exact (step _ (grow n).1 (by simp; omega) (grow n).2).2 he

lemma noGoodOne {s : Word} (g : Good s) (hs : 1 < s.length)
    (hl : s.getLast? = some 1) : False := by
  refine noFixed ?_ g hs hl
  intro t h ht hlast
  rcases h.small (Or.inl hlast) with h|⟨h,hne,_⟩
  · exact h
  · have hh : t.getLast? ≠ some 2 := by simp [hlast]
    exact False.elim (noMarkTwo (s := R t) ⟨(hnew ht hh).not.mp hne,t,by omega,hh,rfl,h⟩)

/-- Every remaining path would eventually append a single fixed letter forever. -/
lemma noGood {t : Word} (g : Good t) : False := by
  obtain ⟨a,_,h,_,_⟩ := g.next
  obtain ⟨x,_,gx,_,_⟩ := h.next
  refine noFixed (x := x) ?_ gx (by simp) (by simp)
  intro u hu hlen hl
  obtain ⟨b,hb,gn,hne,hm⟩ := hu.next
  by_cases he : b = x
  · subst b
    exact ⟨gn,hne⟩
  by_cases hx : x = 1
  · subst x
    exact False.elim (noGoodOne hu hlen hl)
  by_cases h1 : b = 1
  · subst b
    exact False.elim (noGoodOne gn (by simp; omega) (by simp))
  exact False.elim (hne ((hm 1 le_rfl (by omega)).trans
    (hsame u 1 b (by simp [hl,hx]) (by simp [hl,Ne.symm he]))))

end OMA.S_oeis_a392406

open OMA.S_oeis_a392406

theorem OMA.solution : type_of% @OMA.S_oeis_a392406.main := by
  intro s hs
  by_contra! h
  have live : Live s := h
  obtain ⟨k,hk,hne,_⟩ := live.first (H s) rfl
  have hlen : 0 < s.length := List.length_pos_of_ne_nil hs
  refine noGood (t := R (s ++ List.replicate (k+1) (H s : ℤ))) ⟨_,hk,by simp; omega,?_,rfl⟩
  rw [rep_end _ k] at hne ⊢
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, ne_eq,
    Option.some.injEq]
  exact Ne.symm hne
