import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

-- Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra

namespace PolynomialThickness

open Finset

/-- The coefficient of degree s in the square of the binary polynomial with support A. -/
def squareCoeff (A : Finset ℕ) (s : ℕ) : ℕ :=
  (A.filter fun i => i ≤ s ∧ s - i ∈ A).card

/-- The binary polynomial over the natural numbers with support A. -/
noncomputable def binaryPoly (A : Finset ℕ) : Polynomial ℕ := ∑ i ∈ A, Polynomial.X ^ i

theorem binaryPoly_coeff (A : Finset ℕ) (s : ℕ) :
    (binaryPoly A).coeff s = if s ∈ A then 1 else 0 := by
  simp [binaryPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]

theorem coeff_square_eq (A : Finset ℕ) (s : ℕ) :
    (binaryPoly A ^ 2).coeff s = squareCoeff A s := by
  rw [pow_two]
  conv_lhs => arg 1; arg 2; unfold binaryPoly
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff, squareCoeff, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.coeff_mul_X_pow', binaryPoly_coeff]
  by_cases his : i ≤ s <;> simp [his]

/-- Sites contributing to the coefficient of degree s before omissions. -/
def activeSites (F : Finset ℕ) (s : ℕ) : Finset ℕ :=
  F.filter fun i => i ≤ s ∧ s-i ∈ F

/-- The exact correction for omitted sites in any finite support. -/
theorem damage_identity (F H : Finset ℕ) (s : ℕ) (hH : H ⊆ F) :
    squareCoeff (F \ H) s + 2 * ((activeSites F s) ∩ H).card =
      squareCoeff F s + squareCoeff H s := by
  let W := activeSites F s
  let L := W ∩ H
  let R := W.filter fun i => s-i ∈ H
  have reflect {i} (hi : i ∈ W) : s-i ∈ W ∧ s-(s-i) = i := by
    simp only [W, activeSites, Finset.mem_filter] at hi ⊢
    have heq : s-(s-i) = i := by omega
    exact ⟨⟨hi.2.2, Nat.sub_le _ _, by simpa only [heq] using hi.1⟩, heq⟩
  have same : L.card = R.card := by
    apply Finset.card_bij (fun i _ => s-i)
    · intro i hi
      obtain ⟨hw, hh⟩ := Finset.mem_inter.mp hi
      obtain ⟨hw', heq⟩ := reflect hw
      exact Finset.mem_filter.mpr ⟨hw', by simpa only [heq] using hh⟩
    · intro i hi j hj eq
      have hi' := (reflect (Finset.mem_inter.mp hi).1).2
      have hj' := (reflect (Finset.mem_inter.mp hj).1).2
      omega
    · intro j hj
      obtain ⟨hw, hh⟩ := Finset.mem_filter.mp hj
      obtain ⟨hw', heq⟩ := reflect hw
      exact ⟨s-j, Finset.mem_inter.mpr ⟨hw',hh⟩, heq⟩
  have both : L ∩ R = activeSites H s := by
    ext i
    simp only [L, R, W, activeSites, Finset.mem_filter, Finset.mem_inter]
    grind
  have live : W \ (L ∪ R) = activeSites (F \ H) s := by
    ext i
    simp only [L, R, W, activeSites, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_union]
    tauto
  have contained : L ∪ R ⊆ W := Finset.union_subset
    (Finset.inter_subset_left) (Finset.filter_subset _ _)
  have hunion := Finset.card_union_add_card_inter L R
  have hremainder := Finset.card_sdiff_add_card_eq_card contained
  rw [both, same] at hunion
  rw [live] at hremainder
  change (activeSites (F \ H) s).card + 2 * L.card = W.card + (activeSites H s).card
  omega

def exponents (n : ℕ) : Finset ℕ := range (n + 1)

/-- Fixed leading and constant coefficients allow only interior exponents to be absent. -/
def interior (n : ℕ) : Finset ℕ := Ioo 0 n

/-- If the holes are symmetric about n/2, the central coefficient reaches
the support size and hence realizes the maximum. -/
theorem centeredConstruction {n : ℕ} {H : Finset ℕ} (mirror : ∀ i ∈ H, n-i ∈ H) :
    let A := exponents n \ H
    squareCoeff A n = A.card ∧ ∀ s, squareCoeff A s ≤ A.card := by
  let A := exponents n \ H
  constructor
  · apply Finset.card_filter_eq_iff.mpr
    intro i hi
    obtain ⟨inF, present⟩ := Finset.mem_sdiff.mp hi
    have bound : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp inF)
    refine ⟨bound, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    intro absent
    have contradiction := mirror (n-i) absent
    rw [show n-(n-i) = i by omega] at contradiction
    exact present contradiction
  · exact fun _ => Finset.card_le_card (Finset.filter_subset _ _)

/-- A nonempty set of holes symmetric about (n+1)/2 makes the thickness
exactly one less than the surviving support size. -/
theorem offCenterConstruction {n : ℕ} {H : Finset ℕ} (inter : H ⊆ interior n)
    (nonempty : H.Nonempty) (mirror : ∀ i ∈ H, n+1-i ∈ H) :
    let A := exponents n \ H
    squareCoeff A (n+1) + 1 = A.card ∧ ∀ s, squareCoeff A s < A.card := by
  let F := exponents n
  let A := F \ H
  change squareCoeff A (n+1) + 1 = A.card ∧ ∀ s, squareCoeff A s < A.card
  have inside : ∀ i ∈ H, 0 < i ∧ i < n := fun i hi => Finset.mem_Ioo.mp (inter hi)
  have hsub : H ⊆ F := by
    intro i hi
    simpa [F, exponents] using Nat.lt_succ_of_lt (inside i hi).2
  have window : activeSites F (n+1) = Icc 1 n := by
    ext i
    simp only [F, activeSites, exponents, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  have full : squareCoeff F (n+1) = n := by
    change (activeSites F (n+1)).card = n
    rw [window, Nat.card_Icc]
    omega
  have holeFull : squareCoeff H (n+1) = H.card := by
    apply Finset.card_filter_eq_iff.mpr
    intro i hi
    exact ⟨by have := (inside i hi).2; omega, mirror i hi⟩
  have windowContains : H ⊆ activeSites F (n+1) := by
    rw [window]
    intro i hi
    have bounds := inside i hi
    exact Finset.mem_Icc.mpr (by omega)
  have damage := damage_identity F H (n+1) hsub
  rw [Finset.inter_eq_right.mpr windowContains, full, holeFull] at damage
  have cardA : A.card + H.card = n+1 := by
    simpa [A, F, exponents] using Finset.card_sdiff_add_card_eq_card hsub
  constructor
  · change squareCoeff (F \ H) (n+1) + 1 = (F \ H).card
    change (F \ H).card + H.card = n+1 at cardA
    omega
  · intro s
    by_contra! fail
    have eq : squareCoeff A s = A.card := le_antisymm
      (Finset.card_le_card (Finset.filter_subset _ _)) fail
    have symmetric : ∀ i ∈ A, i ≤ s ∧ s-i ∈ A := Finset.card_filter_eq_iff.mp eq
    have zeroIn : 0 ∈ A := by
      simp only [A, F, exponents, Finset.mem_sdiff, Finset.mem_range]
      exact ⟨by omega, by intro hz; have := (inside 0 hz).1; omega⟩
    have lastIn : n ∈ A := by
      simp only [A, F, exponents, Finset.mem_sdiff, Finset.mem_range]
      exact ⟨by omega, by intro hz; have := (inside n hz).2; omega⟩
    have atZero := (symmetric 0 zeroIn).2
    simp only [Nat.sub_zero, A, F, exponents, Finset.mem_sdiff, Finset.mem_range] at atZero
    have center : s = n := by have := (symmetric n lastIn).1; omega
    subst s
    let x := H.max' nonempty
    have hx : x ∈ H := H.max'_mem nonempty
    have bound := (inside x hx).2
    have reflected : n-x ∈ H := by
      by_contra absent
      have present : n-x ∈ A := Finset.mem_sdiff.mpr
        ⟨Finset.mem_range.mpr (by omega), absent⟩
      have back := (symmetric (n-x) present).2
      have recover : n-(n-x) = x := by omega
      rw [recover] at back
      exact (Finset.mem_sdiff.mp back).2 hx
    have next := mirror (n-x) reflected
    have back : n+1-(n-x) = x+1 := by omega
    rw [back] at next
    have tooLarge : x+1 ≤ x := H.le_max' _ next
    omega

def largeAtSome (centers : Finset ℕ) (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ s ∈ centers, k ≤ squareCoeff A s

instance (centers A : Finset ℕ) (k : ℕ) : Decidable (largeAtSome centers A k) :=
  inferInstanceAs (Decidable (∃ s ∈ centers, k ≤ squareCoeff A s))

/-- All omissions giving a polynomial of thickness at least k. -/
def allLarge (n k : ℕ) : Finset (Finset ℕ) :=
  (interior n).powerset.filter fun H => largeAtSome (range (2*n+1)) (exponents n \ H) k

/-- Fixed-cardinality subsets are generated by the Pascal recursion for powersetCard. -/
def boundedOmissions (n d : ℕ) : Finset (Finset ℕ) :=
  (range (d+1)).biUnion fun j => (interior n).powersetCard j

def centralLarge (n k : ℕ) : Finset (Finset ℕ) :=
  (boundedOmissions n (n+1-k)).filter fun H =>
    largeAtSome (Icc (k-1) (2*n+1-k)) (exponents n \ H) k

theorem centralWindow {n k s : ℕ} {A : Finset ℕ} (hA : A ⊆ exponents n)
    (hs : s ≤ 2*n) (hk : k ≤ squareCoeff A s) :
    k - 1 ≤ s ∧ s ≤ 2*n+1-k := by
  have hi : (A.filter fun i => i ≤ s ∧ s - i ∈ A) ⊆ Icc (s-n) (min n s) := by
    intro i him
    obtain ⟨hia, his, hother⟩ := Finset.mem_filter.mp him
    have hi := hA hia
    have hj := hA hother
    simp only [exponents, mem_range] at hi hj
    apply Finset.mem_Icc.mpr
    omega
  have hcnt := Finset.card_le_card hi
  rw [Nat.card_Icc] at hcnt
  unfold squareCoeff at hk
  omega

theorem centralLarge_eq (n k : ℕ) (hk : 0 < k) : allLarge n k = centralLarge n k := by
  apply Finset.ext
  intro H
  unfold allLarge centralLarge
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [mem_powerset, boundedOmissions, mem_biUnion, mem_range, mem_powersetCard,
    largeAtSome, mem_Icc]
  constructor
  · rintro ⟨hH, s, hs, hks⟩
    have sub : H ⊆ exponents n := by
      intro i hi
      have bound := (Finset.mem_Ioo.mp (hH hi)).2
      simpa [exponents] using Nat.lt_succ_of_lt bound
    have hcard : k ≤ (exponents n \ H).card :=
      hks.trans (Finset.card_le_card (Finset.filter_subset _ _))
    rw [Finset.card_sdiff_of_subset sub, exponents, Finset.card_range] at hcard
    obtain ⟨hl, hr⟩ := centralWindow (Finset.sdiff_subset) (by omega : s ≤ 2*n) hks
    exact ⟨⟨H.card, by omega, hH, rfl⟩, s, ⟨hl, hr⟩, hks⟩
  · rintro ⟨⟨j, hj, hH, hcard⟩, s, ⟨hl, hr⟩, hks⟩
    exact ⟨hH, s, by omega, hks⟩

/-- The difference of cumulative counts gives the exact triangle entry. -/
def entry (n k : ℕ) : ℕ := (allLarge n k).card - (allLarge n (k+1)).card

theorem entry_eq_exact (n k : ℕ) : entry n k =
    ((interior n).powerset.filter fun H =>
      largeAtSome (range (2*n+1)) (exponents n \ H) k ∧
      ¬ largeAtSome (range (2*n+1)) (exponents n \ H) (k+1)).card := by
  have hsub : allLarge n (k+1) ⊆ allLarge n k := by
    intro H hH
    rcases Finset.mem_filter.mp hH with ⟨hH, s, hs, h⟩
    exact Finset.mem_filter.mpr ⟨hH, s, hs, by omega⟩
  rw [entry, ← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext H
  simp only [Finset.mem_sdiff, allLarge, Finset.mem_filter]
  tauto

theorem entry_fixed_deficit (n k : ℕ) (hk : 0 < k) :
    entry n k = (centralLarge n k).card - (centralLarge n (k+1)).card := by
  rw [entry, centralLarge_eq n k hk, centralLarge_eq n (k+1) (by omega)]

end PolynomialThickness
