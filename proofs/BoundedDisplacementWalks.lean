import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Init.Data.Nat.Bitwise.Lemmas

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.

namespace BoundedDisplacement

/-- Bit zero is the oldest column. The initial low k bits stand for
the fake columns preceding the first genuine column. -/
def rowMask (k : ℕ) (offset : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2^k - 1
  | t+1 => (rowMask k offset t ||| 2^(offset t)) >>> 1

/-- Bit h just before row t records occupation of absolute column t+h. -/
theorem rowMask_bit (k : ℕ) (offset : ℕ → ℕ) (t h : ℕ) :
    (rowMask k offset t).testBit h = true ↔
      t+h < k ∨ ∃ r < t, r + offset r = t+h := by
  induction t generalizing h with
  | zero => simp [rowMask]
  | succ t ih =>
    simp only [rowMask, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ((fake | ⟨r,hr,used⟩) | new)
      · left; omega
      · right; exact ⟨r,by omega,by omega⟩
      · right; exact ⟨t,by omega,by omega⟩
    · rintro (fake | ⟨r,hr,used⟩)
      · left; left; omega
      · by_cases eq : r = t
        · right; subst r; omega
        · left; right; exact ⟨r,by omega,by omega⟩

abbrev Offsets (n k : ℕ) := Fin n → Fin (2*k + 1)

def offsetAt {n k : ℕ} (w : Offsets n k) (t : ℕ) : ℕ :=
  if h : t<n then (w ⟨t,h⟩).val else 0

@[simp] theorem offsetAt_val {n k} (w : Offsets n k) (i : Fin n) :
    offsetAt w i.val = (w i).val := by simp [offsetAt, i.isLt]

/-- These are exactly the legal per-row tests and the return-to-boundary
condition in the row-by-row transfer. -/
def ClosedWalk {n k : ℕ} (w : Offsets n k) : Prop :=
  (∀ i : Fin n,
    (w i).val ≠ k ∧
    (rowMask k (offsetAt w) i.val).testBit (w i).val = false ∧
    (rowMask k (offsetAt w) i.val ||| 2^(w i).val).testBit 0 = true) ∧
  rowMask k (offsetAt w) n = 2^k - 1

def IsBoundedDerangement {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, σ i ≠ i ∧ (σ i).val ≤ i.val+k ∧ i.val ≤ (σ i).val+k

/-- A permutation realizes a word when the two conventions for addressing
each chosen column agree. -/
def Realizes {n k : ℕ} (w : Offsets n k) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, i.val + (w i).val = k + (σ i).val

theorem exists_perm_of_closed {n k} {w : Offsets n k} (hw : ClosedWalk w) :
    ∃ σ : Equiv.Perm (Fin n), IsBoundedDerangement k σ ∧ Realizes w σ := by
  have fresh (i : Fin n) :
      ¬(i.val+(w i).val < k ∨ ∃ r < i.val, r + offsetAt w r = i.val+(w i).val) := by
    intro h
    have h' := (rowMask_bit k (offsetAt w) i.val (w i).val).mpr h
    simp [(hw.1 i).2.1] at h'
  have lo (i : Fin n) : k ≤ i.val+(w i).val := by
    have h := fresh i
    omega
  have hi (i : Fin n) : i.val+(w i).val < k+n := by
    by_contra! h
    let j := i.val+(w i).val-n
    have abs : n+j = i.val+(w i).val := by dsimp [j]; omega
    have occupied := (rowMask_bit k (offsetAt w) n j).mpr
      (Or.inr ⟨i.val,i.isLt,by simpa using abs.symm⟩)
    rw [hw.2,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at occupied
    omega
  let f (i : Fin n) : Fin n := ⟨i.val+(w i).val-k,by have := hi i; omega⟩
  have hf (i : Fin n) : i.val+(w i).val = k+(f i).val := by
    have := lo i
    dsimp [f]
    omega
  have earlier (a b : Fin n) (order : a.val < b.val) : f a ≠ f b := by
    intro eq
    have A := hf a
    have B := hf b
    have E := congrArg Fin.val eq
    exact fresh b <| Or.inr ⟨a.val,order,by rw [offsetAt_val]; omega⟩
  have inj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a.val b.val with eq | eq | eq
    · exact (earlier _ _ eq hab).elim
    · exact Fin.ext eq
    · exact (earlier _ _ eq hab.symm).elim
  let σ := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨σ, ?_, hf⟩
  intro i
  have eq := hf i
  have hband := (w i).isLt
  have hfixed := (hw.1 i).1
  change f i ≠ i ∧ (f i).val ≤ i.val+k ∧ i.val ≤ (f i).val+k
  refine ⟨fun h => hfixed (by have := congrArg Fin.val h; omega), by omega, by omega⟩



theorem closed_of_realizes {n k} {w : Offsets n k} {σ : Equiv.Perm (Fin n)}
    (hb : IsBoundedDerangement k σ) (hw : Realizes w σ) : ClosedWalk w := by
  constructor
  · intro i
    have hi := hw i
    refine ⟨?_,?_,?_⟩
    · intro bad
      apply (hb i).1
      apply Fin.ext
      omega
    · apply Bool.eq_false_iff.mpr
      intro yes
      obtain fake | ⟨r,hr,used⟩ := (rowMask_bit k (offsetAt w) i.val (w i).val).mp yes
      · omega
      · let r' : Fin n := ⟨r,by have := i.isLt; omega⟩
        have hr' : offsetAt w r = (w r').val := offsetAt_val w r'
        have er := hw r'
        have rv : r'.val=r := rfl
        have e : σ r' = σ i := Fin.ext (by omega)
        have := congrArg Fin.val (σ.injective e)
        omega
    · simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
      by_cases fake : i.val < k
      · left
        exact (rowMask_bit k (offsetAt w) i.val 0).mpr <| Or.inl (by omega)
      · let c : Fin n := ⟨i.val-k,by have := i.isLt; omega⟩
        let r := σ.symm c
        have ec : σ r=c := σ.apply_symm_apply c
        have ecv : (σ r).val=i.val-k := congrArg Fin.val ec
        have displacement := (hb r).2.2
        have hr := hw r
        by_cases eq : r=i
        · right
          rw [eq] at hr ecv
          omega
        · left
          have order : r.val < i.val := by
            have ne : r.val ≠ i.val := fun h => eq (Fin.ext h)
            omega
          apply (rowMask_bit k (offsetAt w) i.val 0).mpr
          exact Or.inr ⟨r.val,order,by rw [offsetAt_val]; omega⟩
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [rowMask_bit,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    constructor
    · rintro (fake | ⟨r,hr,used⟩)
      · omega
      · let r' : Fin n := ⟨r,hr⟩
        have hv : offsetAt w r = (w r').val := offsetAt_val w r'
        have cp := hw r'
        have cv := (σ r').isLt
        have rv : r'.val = r := rfl
        omega
    · intro hj
      by_cases fake : n+j < k
      · exact Or.inl fake
      · let c : Fin n := ⟨n+j-k,by omega⟩
        let r := σ.symm c
        have hv : (σ r).val=n+j-k := congrArg Fin.val (σ.apply_symm_apply c)
        have hr := hw r
        exact Or.inr ⟨r.val,r.isLt,by rw [offsetAt_val]; omega⟩

def permutationOffsets {n k} (σ : Equiv.Perm (Fin n)) (h : IsBoundedDerangement k σ) :
    Offsets n k := fun i => ⟨k+(σ i).val-i.val,by have := (h i).2.1; omega⟩

theorem realizes_permutationOffsets {n k} (σ : Equiv.Perm (Fin n))
    (h : IsBoundedDerangement k σ) : Realizes (permutationOffsets σ h) σ := by
  intro i
  have := (h i).2.2
  dsimp [permutationOffsets]
  omega

/-- The row-at-a-time bitmask transfer counts actual bounded-displacement
derangements for every order and every width, including zero. -/
noncomputable def closedWalkEquivDerangement (n k : ℕ) :
    {w : Offsets n k // ClosedWalk w} ≃
    {σ : Equiv.Perm (Fin n) // IsBoundedDerangement k σ} where
  toFun w := ⟨(exists_perm_of_closed w.property).choose,
              (exists_perm_of_closed w.property).choose_spec.1⟩
  invFun σ := ⟨permutationOffsets σ.val σ.property,
               closed_of_realizes σ.property (realizes_permutationOffsets σ.val σ.property)⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have eq := (exists_perm_of_closed w.property).choose_spec.2 i
    change k+((exists_perm_of_closed w.property).choose i).val - i.val = (w.val i).val
    omega
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply Fin.ext
    let w := permutationOffsets σ.val σ.property
    have good : ClosedWalk w := closed_of_realizes σ.property (realizes_permutationOffsets _ _)
    have eq1 := (exists_perm_of_closed good).choose_spec.2 i
    have eq2 := realizes_permutationOffsets σ.val σ.property i
    change ((exists_perm_of_closed good).choose i).val = (σ.val i).val
    change i.val+(w i).val = k+(σ.val i).val at eq2
    omega

/-- Cardinal form of the bijection, specialized in the paper to k = 7, 8 and 9. -/
theorem row_transfer_count_eq_derangement_count (n k : ℕ) :
    Nat.card {w : Offsets n k // ClosedWalk w} =
      Nat.card {σ : Equiv.Perm (Fin n) // IsBoundedDerangement k σ} :=
  Nat.card_congr (closedWalkEquivDerangement n k)

end BoundedDisplacement
