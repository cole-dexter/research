import BoundedDisplacementPaired
import BoundedDisplacementOrder

/-! The equivalence between paired matching traces and bounded-displacement
derangements. It gives an all-index recurrence for the actual permutation counts.
Co-authors and owners are Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/
namespace BoundedDisplacement.Paired

/-- The unmatched vertices on one side of a paired walk. -/
structure Ledger (k n : ℕ) where
  mask : ℕ → Mask k
  consume : ℕ → Option (Fin k)
  pending : ℕ → Bool
  initial : mask 0 = ∅
  final : mask n = ∅
  legal : ∀ t, t < n → maskMove (mask t) (consume t) (pending t) (mask (t+1))

namespace Ledger
variable {k n : ℕ} (L : Ledger k n)

def visible (t i : ℕ) : Prop := ∃ a ∈ L.mask t, i + a.val + 1 = t

theorem take_visible {t i} (ht : t < n) (h : Takes L.consume t i) : L.visible t i := by
  obtain ⟨a, htake, age⟩ := h
  exact ⟨a, (L.legal t ht).1 a htake, age⟩

theorem visible_succ {t i} (ht : t<n) :
    L.visible (t+1) i ↔ (i=t ∧ L.pending t=true) ∨
      (L.visible t i ∧ ¬ Takes L.consume t i) := by
  obtain ⟨takeValid, keepFits, insertFits, maskSpec⟩ := L.legal t ht
  constructor
  · rintro ⟨b, hb, age⟩
    rcases (maskSpec b).mp hb with ⟨zero, new⟩ | ⟨a, ha, unused, older⟩
    · exact Or.inl ⟨by omega,new⟩
    · apply Or.inr
      refine ⟨⟨a, ha, by omega⟩, ?_⟩
      rintro ⟨c, used, oldAge⟩
      have : a = c := Fin.ext (by omega)
      exact unused (this ▸ used)
  · rintro (⟨rfl, new⟩ | ⟨⟨a, ha, age⟩, notUsed⟩)
    · let b : Fin k := ⟨0, insertFits new⟩
      exact ⟨b, (maskSpec b).mpr (Or.inl ⟨rfl, new⟩), by rfl⟩
    · have unused : L.consume t ≠ some a := fun h => notUsed ⟨a,h,age⟩
      let b : Fin k := ⟨a.val+1,keepFits a ha unused⟩
      exact ⟨b, (maskSpec b).mpr (Or.inr ⟨a,ha,unused,rfl⟩), by dsimp [b]; omega⟩

theorem visible_iff {t i} (ht : t ≤ n) :
    L.visible t i ↔ i<t ∧ L.pending i=true ∧ ∀ u<t, ¬ Takes L.consume u i := by
  induction t with
  | zero => simp [visible,L.initial]
  | succ t ih =>
    rw [L.visible_succ (by omega), ih (by omega)]
    have later : ∀ u, Takes L.consume u i → i<u := by
      rintro u ⟨a,used,age⟩
      omega
    constructor
    · rintro (⟨rfl, fresh⟩ | ⟨⟨older, fresh, before⟩, current⟩)
      · refine ⟨by omega, fresh, ?_⟩
        intro u hu taken
        have := later u taken
        omega
      · refine ⟨by omega, fresh, ?_⟩
        intro u hu
        by_cases h : u=t
        · simpa [h] using current
        · exact before u (by omega)
    · rintro ⟨hi, fresh, before⟩
      by_cases h : i=t
      · exact Or.inl ⟨h,h ▸ fresh⟩
      · exact Or.inr ⟨⟨by omega,fresh,fun u hu => before u (by omega)⟩, before t (by omega)⟩

theorem pending_iff {i} (hi : i<n) :
    L.pending i=true ↔ ∃ t<n, Takes L.consume t i := by
  constructor
  · intro fresh
    by_contra! never
    obtain ⟨a,ha,_⟩ := (L.visible_iff (Nat.le_refl n)).mpr ⟨hi,fresh,never⟩
    simp [L.final] at ha
  · rintro ⟨t,ht,h⟩
    exact ((L.visible_iff (by omega)).mp (L.take_visible ht h)).2.1

theorem take_time_unique {t u i} (ht : t<n) (hu : u<n)
    (h : Takes L.consume t i) (g : Takes L.consume u i) : t=u := by
  have first := ((L.visible_iff (by omega)).mp (L.take_visible ht h)).2.2
  have second := ((L.visible_iff (by omega)).mp (L.take_visible hu g)).2.2
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact second t lt h
  · exact first u gt g

theorem age_lt_time {t} (ht : t ≤ n) {a : Fin k} (ha : a ∈ L.mask t) : a.val<t := by
  induction t generalizing a with
  | zero => simp [L.initial] at ha
  | succ t ih =>
    rcases ((L.legal t (by omega)).2.2.2 a).mp ha with ⟨zero,new⟩ | ⟨b,hb,notUsed,age⟩
    · omega
    · have := ih (by omega) hb
      omega

theorem old_vertex {t} (ht : t<n) {a : Fin k} (ha : L.consume t=some a) :
    ∃ i : Fin n, Takes L.consume t i.val := by
  have age := L.age_lt_time (by omega) ((L.legal t ht).1 a ha)
  exact ⟨⟨t-a.val-1,by omega⟩,a,ha,by simp; omega⟩

end Ledger

variable {k n : ℕ}

def rowLedger (tr : Trace k n (boundary k)) : Ledger k n where
  mask t := (tr.state t).2.1.val
  consume t := (tr.choice t).1
  pending t := (tr.choice t).2.isNone
  initial := by rw [tr.source]; rfl
  final := by rw [tr.future n (by omega)]; rfl
  legal t ht := (tr.legal t ht).1

def colLedger (tr : Trace k n (boundary k)) : Ledger k n where
  mask t := (tr.state t).2.2.val
  consume t := (tr.choice t).2
  pending t := (tr.choice t).1.isNone
  initial := by rw [tr.source]; rfl
  final := by rw [tr.future n (by omega)]; rfl
  legal t ht := (tr.legal t ht).2

private theorem takes_index_unique {consume : ℕ → Option (Fin k)} {t i j : ℕ}
    (hi : Takes consume t i) (hj : Takes consume t j) : i=j := by
  obtain ⟨a,h,old⟩ := hi
  obtain ⟨b,g,older⟩ := hj
  have same : a=b := Option.some.inj (h.symm.trans g)
  subst b
  omega

private theorem unique_partner (L R : Ledger k n) (cross : ∀ t, L.pending t=(R.consume t).isNone)
    (i : Fin n) : ∃! j : Fin n, Takes L.consume j.val i.val ∨ Takes R.consume i.val j.val := by
  cases h : R.consume i.val with
  | none =>
    have pending : L.pending i.val=true := by simp [cross,h]
    obtain ⟨t,ht,took⟩ := (L.pending_iff i.isLt).mp pending
    refine ⟨⟨t,ht⟩,Or.inl took,?_⟩
    rintro j (late|⟨a,early,age⟩)
    · exact Fin.ext (L.take_time_unique j.isLt ht late took)
    · rw [h] at early; contradiction
  | some a =>
    obtain ⟨j,took⟩ := R.old_vertex i.isLt h
    refine ⟨j,Or.inr took,?_⟩
    rintro j' (late|early)
    · have present := (L.pending_iff i.isLt).mpr ⟨j'.val,j'.isLt,late⟩
      simp [cross,h] at present
    · exact Fin.ext (takes_index_unique early took)

theorem row_unique (tr : Trace k n (boundary k)) (i : Fin n) :
    ∃! j : Fin n, Incident tr i j :=
  unique_partner (rowLedger tr) (colLedger tr) (fun _ => rfl) i

theorem column_unique (tr : Trace k n (boundary k)) (j : Fin n) :
    ∃! i : Fin n, Incident tr i j := by
  simpa only [Incident, rowLedger, colLedger, or_comm] using
    unique_partner (colLedger tr) (rowLedger tr) (fun _ => rfl) j

theorem incident_bounded {tr : Trace k n (boundary k)} {i j : Fin n} (h : Incident tr i j) :
    j ≠ i ∧ j.val ≤ i.val+k ∧ i.val ≤ j.val+k := by
  rcases h with ⟨a,used,age⟩ | ⟨a,used,age⟩ <;>
    have bound := a.isLt <;> constructor
  · intro e; have := congrArg Fin.val e; omega
  · omega
  · intro e; have := congrArg Fin.val e; omega
  · omega

noncomputable def partner (tr : Trace k n (boundary k)) (i : Fin n) : Fin n :=
  Classical.choose (row_unique tr i)

theorem partner_incident (tr : Trace k n (boundary k)) (i : Fin n) :
    Incident tr i (partner tr i) := (Classical.choose_spec (row_unique tr i)).1

private theorem partner_bijective (tr : Trace k n (boundary k)) : Function.Bijective (partner tr) := by
  constructor
  · intro i j same
    apply (column_unique tr (partner tr j)).unique _ (partner_incident tr j)
    rw [← same]
    exact partner_incident tr i
  · intro j
    obtain ⟨i,incident,_⟩ := column_unique tr j
    exact ⟨i,(row_unique tr i).unique (partner_incident tr i) incident⟩

noncomputable def tracePermutation (tr : Trace k n (boundary k)) :
    {σ : Equiv.Perm (Fin n) // IsBoundedDerangement k σ} :=
  ⟨Equiv.ofBijective (partner tr) (partner_bijective tr),
    fun i => incident_bounded (partner_incident tr i)⟩

theorem tracePermutation_incident (tr : Trace k n (boundary k)) (i : Fin n) :
    Incident tr i ((tracePermutation tr).val i) := partner_incident tr i

private theorem inv_bounded {n k : ℕ} {σ : Equiv.Perm (Fin n)} (h : IsBoundedDerangement k σ) :
    IsBoundedDerangement k σ.symm := by
  intro i
  have hb := h (σ.symm i)
  simp only [Equiv.apply_symm_apply] at hb
  exact ⟨Ne.symm hb.1, hb.2.2, hb.2.1⟩

/-- Ages of previously exposed vertices whose partners are still hidden. -/
private noncomputable def ages {n k : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) : Mask k := by
  classical
  exact Finset.univ.filter (fun a => ∃ j : Fin n, j.val+a.val+1=t ∧ t≤(σ j).val)

private theorem mem_ages {n k : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) (a : Fin k) :
    a ∈ ages σ t ↔ ∃ j : Fin n, j.val+a.val+1=t ∧ t≤(σ j).val := by
  classical
  simp [ages]

private def prefixSet (n t : ℕ) := Finset.univ.filter (fun i : Fin n => i.val<t)

private def crossing {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) :=
  (prefixSet n t).filter (fun i => t≤(σ i).val)

private theorem mem_crossing {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) (j : Fin n) :
    j ∈ crossing σ t ↔ j.val<t ∧ t≤(σ j).val := by simp [crossing,prefixSet]

private theorem card_ages {n k : ℕ} {σ : Equiv.Perm (Fin n)} (h : IsBoundedDerangement k σ)
    (t : ℕ) : (ages (k:=k) σ t).card = (crossing σ t).card := by
  symm
  let age (j : Fin n) (hj : j ∈ crossing σ t) : Fin k := ⟨t-j.val-1, by
    have hb := (h j).2.1
    have hc := (mem_crossing σ t j).mp hj
    omega⟩
  apply Finset.card_bij age
  · intro j hj
    have hc := (mem_crossing σ t j).mp hj
    exact (mem_ages ..).mpr ⟨j,by dsimp [age]; omega,hc.2⟩
  · intro i hi j hj he
    have h1 := (mem_crossing σ t i).mp hi
    have h2 := (mem_crossing σ t j).mp hj
    have he' := congrArg Fin.val he
    dsimp [age] at he'
    apply Fin.ext
    omega
  · intro a ha
    obtain ⟨j,he,hs⟩ := (mem_ages ..).mp ha
    have hj := (mem_crossing σ t j).mpr ⟨by omega,hs⟩
    exact ⟨j,hj,Fin.ext (by dsimp [age]; omega)⟩

private theorem card_crossing {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) :
    (crossing σ t).card = (crossing σ.symm t).card := by
  let inside (π : Equiv.Perm (Fin n)) := (prefixSet n t).filter (fun j => (π j).val<t)
  have partition (π : Equiv.Perm (Fin n)) : (inside π).card + (crossing π t).card =
      (prefixSet n t).card := by
    simpa [inside,crossing] using
      (Finset.card_filter_add_card_filter_not (s:=prefixSet n t) (fun j => (π j).val<t))
  have same : (inside σ).card = (inside σ.symm).card := by
    apply Finset.card_equiv σ
    intro j
    simp [inside,prefixSet, and_comm]
  have h1 := partition σ
  have h2 := partition σ.symm
  omega

private noncomputable def cutState {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsBoundedDerangement k σ) (t : ℕ) : State k := by
  let rows := ages (k:=k) σ t
  let cols := ages (k:=k) σ.symm t
  have size : rows.card < k+1 := by
    have lim := Finset.card_le_univ rows
    simpa [Nat.lt_succ_iff] using lim
  exact ⟨⟨rows.card,size⟩,⟨rows,rfl⟩,⟨cols,by
    change (ages (k:=k) σ.symm t).card = (ages (k:=k) σ t).card
    rw [card_ages (inv_bounded h),card_ages h,card_crossing σ]⟩⟩

private theorem cut_empty {n k : ℕ} {σ : Equiv.Perm (Fin n)} (h : IsBoundedDerangement k σ)
    (t : ℕ) (ht : t=0 ∨ n≤t) : cutState h t = boundary k := by
  have hz (π : Equiv.Perm (Fin n)) : ages (k:=k) π t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨j,hj,hs⟩ := (mem_ages ..).mp ha
    have := (π j).isLt
    omega
  have emptyState (s : State k) (hr : s.2.1.val=∅) (hc : s.2.2.val=∅) : s = boundary k := by
    rcases s with ⟨j,⟨r,hrc⟩,⟨c,hcc⟩⟩
    change r=∅ at hr
    change c=∅ at hc
    subst r
    subst c
    have hj : j = 0 := Fin.ext (by simpa using hrc.symm)
    subst j
    rfl
  exact emptyState _ (hz σ) (hz σ.symm)

private def oldMatch {n k : ℕ} (σ : Equiv.Perm (Fin n)) (h : IsBoundedDerangement k σ)
    (t : ℕ) : Option (Fin k) :=
  if ht : t<n then
    let i : Fin n := ⟨t,ht⟩
    if hp : (σ i).val < t then some ⟨t-(σ i).val-1, by have hb : t ≤ (σ i).val+k := (h i).2.2; omega⟩
    else none
  else none

private theorem match_some {n k : ℕ} (σ : Equiv.Perm (Fin n)) (h : IsBoundedDerangement k σ)
    (t : Fin n) (a : Fin k) : oldMatch σ h t.val = some a ↔ (σ t).val + a.val + 1 = t.val := by
  simp only [oldMatch,dif_pos t.isLt,Fin.eta]
  split
  next hp => simp [Fin.ext_iff]; omega
  next hp => simp; omega

private theorem match_none {n k : ℕ} (σ : Equiv.Perm (Fin n)) (h : IsBoundedDerangement k σ)
    (t : Fin n) : (oldMatch σ h t.val).isNone = true ↔ t.val < (σ t).val := by
  have hd : (σ t).val ≠ t.val := fun hh => (h t).1 (Fin.ext hh)
  simp only [oldMatch,dif_pos t.isLt,Fin.eta]
  split <;> simp_all <;> omega

private theorem consume_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) (h : IsBoundedDerangement k σ)
    (t j : Fin n) (a : Fin k) (ha : j.val+a.val+1=t.val) :
    oldMatch σ.symm (inv_bounded h) t.val = some a ↔ σ j = t := by
  rw [match_some]
  constructor
  · intro hz
    have eq : σ.symm t = j := Fin.ext (by omega)
    rw [← eq,Equiv.apply_symm_apply]
  · rintro rfl
    simpa using ha

private theorem ages_move {n k : ℕ} (σ : Equiv.Perm (Fin n)) (h : IsBoundedDerangement k σ)
    (t : Fin n) :
    maskMove (ages σ t.val) (oldMatch σ.symm (inv_bounded h) t.val)
      (oldMatch σ h t.val).isNone (ages σ (t.val+1)) := by
  have later (a : Fin k) (j : Fin n) (haj : j.val+a.val+1=t.val) (old : t.val≤(σ j).val)
      (kept : oldMatch σ.symm (inv_bounded h) t.val ≠ some a) : t.val < (σ j).val := by
    have hn : σ j ≠ t := fun he => kept ((consume_iff σ h t j a haj).mpr he)
    have hn' : (σ j).val ≠ t.val := fun he => hn (Fin.ext he)
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    apply (mem_ages ..).mpr
    exact ⟨σ.symm t,(match_some σ.symm _ t a).mp ha,by simp⟩
  · intro a ha kept
    obtain ⟨j,haj,old⟩ := (mem_ages ..).mp ha
    have := later a j haj old kept
    have := (h j).2.1
    omega
  · intro fresh
    have ht := (match_none σ h t).mp fresh
    have := (h t).2.1
    omega
  · intro b
    rw [mem_ages]
    constructor
    · rintro ⟨j,hj,hs⟩
      by_cases hb : b.val = 0
      · left
        have he : j=t := Fin.ext (by omega)
        subst j
        exact ⟨hb,(match_none σ h t).mpr (by omega)⟩
      · right
        let a : Fin k := ⟨b.val-1,by have := b.isLt; omega⟩
        have age : j.val+a.val+1=t.val := by dsimp [a]; omega
        have hb' : b.val=a.val+1 := by dsimp [a]; omega
        refine ⟨a,(mem_ages ..).mpr ⟨j,age,by omega⟩,?_,hb'⟩
        intro take
        have ht := (consume_iff σ h t j a age).mp take
        rw [ht] at hs
        omega
    · rintro (⟨hb,fresh⟩ | ⟨a,ha,kept,hb⟩)
      · have ht := (match_none σ h t).mp fresh
        exact ⟨t,by omega,by omega⟩
      · obtain ⟨j,haj,old⟩ := (mem_ages ..).mp ha
        have ht := later a j haj old kept
        exact ⟨j,by omega,by omega⟩

private noncomputable def permutationTrace {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (h : IsBoundedDerangement k σ) : Trace k n (boundary k) where
  state := cutState h
  source := cut_empty h 0 (Or.inl rfl)
  future := fun t ht => cut_empty h t (Or.inr ht)
  choice := fun t => (oldMatch σ.symm (inv_bounded h) t,oldMatch σ h t)
  pastEnd := by intro t ht; simp [oldMatch,show ¬t<n by omega]
  legal := fun t ht => ⟨ages_move σ h ⟨t,ht⟩,ages_move σ.symm (inv_bounded h) ⟨t,ht⟩⟩

/-- Every bounded derangement determines a legal closed paired trace with
its row-column incidences. -/
theorem exists_trace_of_derangement {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (h : IsBoundedDerangement k σ) :
    ∃ tr : Trace k n (boundary k), ∀ i, Incident tr i (σ i) := by
  refine ⟨permutationTrace σ h,?_⟩
  intro j
  have hb := h j
  have ne : (σ j).val ≠ j.val := fun he => hb.1 (Fin.ext he)
  by_cases lt : j.val < (σ j).val
  · left
    let a : Fin k := ⟨(σ j).val-j.val-1,by omega⟩
    have age : j.val+a.val+1=(σ j).val := by dsimp [a]; omega
    exact ⟨a,(consume_iff σ h (σ j) j a age).mpr rfl,age⟩
  · right
    let a : Fin k := ⟨j.val-(σ j).val-1,by omega⟩
    have age : (σ j).val+a.val+1=j.val := by dsimp [a]; omega
    exact ⟨a,(match_some σ h j a).mpr age,age⟩

variable {k n : ℕ}

private theorem earlier {c : ℕ → Option (Fin k)} {t i} (h : Takes c t i) : i<t := by
  obtain ⟨a,used,age⟩ := h
  omega

private theorem recover_age {L R : Ledger k n} {t : Fin n}
    (transfer : ∀ i : Fin n, Takes L.consume t.val i.val → Takes R.consume t.val i.val)
    {a : Fin k} (used : L.consume t.val=some a) : R.consume t.val=some a := by
  obtain ⟨i,took⟩ := L.old_vertex t.isLt used
  obtain ⟨b, next, age⟩ := transfer i took
  obtain ⟨a', orig, old⟩ := took
  have e : a=a' := Option.some.inj (used.symm.trans orig)
  subst a'
  have same : b=a := Fin.ext (by omega)
  simpa only [same] using next

private theorem recover_choice (L R : Ledger k n) (t : Fin n)
    (h : ∀ i : Fin n, Takes L.consume t.val i.val ↔ Takes R.consume t.val i.val) :
    L.consume t.val=R.consume t.val := by
  cases left : L.consume t.val with
  | some a => exact (recover_age (fun i => (h i).mp) left).symm
  | none =>
    cases right : R.consume t.val with
    | none => rfl
    | some a =>
      have bad := recover_age (fun i => (h i).mpr) right
      rw [left] at bad
      contradiction

private theorem row_took (tr : Trace k n (boundary k)) (t i : Fin n) :
    Takes (rowLedger tr).consume t.val i.val ↔ Incident tr i t ∧ i.val<t.val := by
  constructor
  · intro take
    exact ⟨Or.inl take, earlier take⟩
  · rintro ⟨take|wrong,lt⟩
    · exact take
    · have := earlier wrong; omega

private theorem col_took (tr : Trace k n (boundary k)) (t i : Fin n) :
    Takes (colLedger tr).consume t.val i.val ↔ Incident tr t i ∧ i.val<t.val := by
  constructor
  · intro take
    exact ⟨Or.inr take, earlier take⟩
  · rintro ⟨wrong|take,lt⟩
    · have := earlier wrong; omega
    · exact take

theorem choices_of_incident {tr tr' : Trace k n (boundary k)}
    (agree : ∀ i j, Incident tr i j ↔ Incident tr' i j) :
    tr.choice = tr'.choice := by
  funext t
  by_cases ht : t<n
  · let time : Fin n := ⟨t,ht⟩
    apply Prod.ext
    · apply recover_choice (rowLedger tr) (rowLedger tr') time
      intro i
      rw [row_took, row_took, agree]
    · apply recover_choice (colLedger tr) (colLedger tr') time
      intro i
      rw [col_took, col_took, agree]
  · rw [tr.pastEnd t (by omega), tr'.pastEnd t (by omega)]

theorem incident_of_eq_perm {tr tr' : Trace k n (boundary k)}
    (eq : tracePermutation tr = tracePermutation tr') :
    ∀ i j, Incident tr i j ↔ Incident tr' i j := by
  intro i j
  have val : (tracePermutation tr).val i = (tracePermutation tr').val i :=
    congrArg (fun σ => σ.val i) eq
  constructor
  · intro incident
    have e := (row_unique tr i).unique incident (tracePermutation_incident tr i)
    rw [e,val]
    exact tracePermutation_incident tr' i
  · intro incident
    have e := (row_unique tr' i).unique incident (tracePermutation_incident tr' i)
    rw [e,← val]
    exact tracePermutation_incident tr i

theorem permutation_of_realization {tr : Trace k n (boundary k)}
    (σ : {σ : Equiv.Perm (Fin n) // IsBoundedDerangement k σ})
    (realizes : ∀ i, Incident tr i (σ.val i)) : tracePermutation tr = σ := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact (row_unique tr i).unique (tracePermutation_incident tr i) (realizes i)

theorem tracePermutation_injective {k n : ℕ} :
    Function.Injective (@tracePermutation k n) := by
  intro tr tr' eq
  exact trace_ext_choices (choices_of_incident (incident_of_eq_perm eq))

/-- The paired transfer counts exactly the bounded-displacement derangements. -/
noncomputable def traceEquivPermutation (k n : ℕ) :
    Trace k n (boundary k) ≃ {σ : Equiv.Perm (Fin n) // IsBoundedDerangement k σ} := by
  apply Equiv.ofBijective tracePermutation
  refine ⟨tracePermutation_injective, ?_⟩
  intro σ
  obtain ⟨tr,h⟩ := exists_trace_of_derangement σ.val σ.property
  exact ⟨tr,permutation_of_realization σ h⟩

theorem pairedCount_eq_derangements (k n : ℕ) : pairedCount k n (boundary k) =
    Nat.card {σ : Equiv.Perm (Fin n) // IsBoundedDerangement k σ} :=
  (pairedCount_eq_card_trace k n (boundary k)).trans
    (Nat.card_congr (traceEquivPermutation k n))

end BoundedDisplacement.Paired

namespace BoundedDisplacement

/-- Counts of paired walks returning to the empty state are exactly the numbers
of permutations with nonzero displacement bounded by k. -/
theorem pairedCount_eq_derangementCount (k n : ℕ) :
    Paired.pairedCount k n (Paired.boundary k) = derangementCount k n :=
  Paired.pairedCount_eq_derangements k n

/-- The sharp candidate order is an unconditional upper bound for every width.
The characteristic polynomial is integral and monic and its recurrence starts at zero. -/
theorem derangement_integral_recurrence (k : ℕ) :
    ∃ p : Polynomial ℤ, p.Monic ∧ p.natDegree = ((2*k).choose k+2^k)/2 ∧
      ∀ n : ℕ, ∑ i ∈ Finset.range (p.natDegree+1),
        p.coeff i * (derangementCount k (n+i) : ℤ) = 0 := by
  simpa only [pairedCount_eq_derangementCount] using Paired.pairedCount_recurrence k

/-- Rational recurrence in the same coefficient convention as the Padé lower bound. -/
theorem derangement_upper_order (k : ℕ) :
    ∃ c : ℕ → ℚ, c (((2*k).choose k+2^k)/2) = 1 ∧
      RelationFrom (fun n => (derangementCount k n : ℚ)) c (((2*k).choose k+2^k)/2) 0 := by
  obtain ⟨p,hm,hd,hp⟩ := derangement_integral_recurrence k
  refine ⟨fun i => p.coeff i, ?_, ?_⟩
  · change (p.coeff _ : ℚ) = 1
    rw [← hd, hm.coeff_natDegree]
    norm_num
  · intro n _
    rw [← hd]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] using
      congrArg (fun z : ℤ => (z : ℚ)) (hp n)

end BoundedDisplacement
