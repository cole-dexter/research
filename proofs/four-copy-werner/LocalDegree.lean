import Mathlib

/-! # A product compression for the rank bound by local operator degree

The active sites and untouched sites are grouped into two finite index sets.
Local covectors and vectors are paired bilinearly; vector conjugation can
equivalently be absorbed into the covectors.
-/

noncomputable section

open Finset Matrix

namespace WernerLocalDegree

abbrev Word (I D : Type*) := I → D
abbrev Op (W : Type*) := Matrix W W ℂ

variable {S T D W K : Type*} [Fintype S] [Fintype D]

/-- Ordinary tensor product, given in the product computational basis. -/
def tensor (A : S → Op D) : Op (Word S D) :=
  fun i j => ∏ s, A s (i s) (j s)

/-- A product covector on the active sites with the spectator identity wire. -/
def left [DecidableEq W] (u : S → D → ℂ) : Matrix W (Word S D × W) ℂ :=
  fun w i => (∏ s, u s (i.1 s)) * (1 : Op W) w i.2

/-- A product ket on the active sites with the spectator identity wire. -/
def right [DecidableEq W] (v : S → D → ℂ) : Matrix (Word S D × W) W ℂ :=
  fun j w => (∏ s, v s (j.1 s)) * (1 : Op W) j.2 w

def test (u : D → ℂ) (A : Op D) (v : D → ℂ) : ℂ :=
  ∑ i, ∑ j, u i * A i j * v j

open scoped Kronecker

/-- Contracting an actual product matrix factors into the one-site tests
and leaves the spectator matrix acting on its original index space. -/
theorem compress_tensor [DecidableEq S] [Fintype W] [DecidableEq W] (u v : S → D → ℂ)
    (A : S → Op D) (B : Op W) :
    left (W := W) u * (tensor A ⊗ₖ B) * right (W := W) v = (∏ s, test (u s) (A s) (v s)) • B := by
  classical
  ext p q
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, left, right, tensor, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [test, Fintype.prod_sum, Finset.prod_mul_distrib]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The arbitrary common index records terms of the expansion. If each
term either has identity on the untouched sites or is killed at a tested
site, the compressed operator is a scalar matrix. -/
theorem compress_sum [DecidableEq S] [Fintype W] [DecidableEq W] (terms : Finset K) (c : K → ℂ)
    (A : K → S → Op D) (B : K → Op W) (u v : S → D → ℂ)
    (survives : ∀ k ∈ terms, c k = 0 ∨ B k = 1 ∨ ∃ s, test (u s) (A k s) (v s) = 0) :
    left (W := W) u * (∑ k ∈ terms, c k • (tensor (A k) ⊗ₖ B k)) * right (W := W) v =
      (∑ k ∈ terms, c k * ∏ s, test (u s) (A k s) (v s)) • (1 : Op W) := by
  classical
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_smul, Matrix.smul_mul, compress_tensor]
  rcases survives k hk with hz | h | ⟨s, hs⟩
  · simp [hz]
  · rw [h, smul_smul]
  · have hz : (∏ t, test (u t) (A k t) (v t)) = 0 := Finset.prod_eq_zero (Finset.mem_univ s) hs
    simp [hz]

/-- A nonzero scalar identity compression gives a lower bound on the
rank of the original matrix, irrespective of the two maps' dimensions. -/
theorem rank_of_compression {I J : Type*} [Fintype I] [Fintype J] [Fintype W] [DecidableEq W]
    (X : Matrix I J ℂ) (L : Matrix W I ℂ) (R : Matrix J W ℂ) (c : ℂ) (hc : c ≠ 0)
    (eqn : L * X * R = c • (1 : Op W)) : Fintype.card W ≤ X.rank := by
  calc
    _ = (c • (1 : Op W)).rank := by
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc), Matrix.rank_one]
    _ = (L*X*R).rank := by rw [eqn]
    _ ≤ (L*X).rank := Matrix.rank_mul_le_left _ _
    _ ≤ X.rank := Matrix.rank_mul_le_right _ _

section Tomography

variable {D : Type*} [Fintype D] [DecidableEq D]

private def delta (i : D) (j : D) : ℂ := if i = j then 1 else 0

private theorem test_delta (i j : D) (A : Op D) :
    test (delta i) A (delta j) = A i j := by
  classical
  simp [test, delta, mul_ite, ite_mul]

private theorem test_difference (i o : D) (A : Op D) :
    test (delta i + delta o) A (delta i - delta o) =
      A i i - A i o + A o i - A o o := by
  simp only [test, Pi.add_apply, Pi.sub_apply, add_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  change (test (delta i) A (delta i) + test (delta o) A (delta i)) -
      (test (delta i) A (delta o) + test (delta o) A (delta o)) = _
  simp only [test_delta]
  ring

/-- The matrix coordinates modulo the identity: off-diagonal entries and
diagonal differences from the reference coordinate `o`. -/
def coefficient (o i j : D) (A : Op D) : ℂ :=
  if i=j then A i i-A o o else A i j

/-- Three explicitly chosen incident covector/ket pairs. Their signed
combination recovers the indicated coordinate modulo scalar matrices. -/
def probes (o i j : D) : Fin 3 → (D → ℂ) × (D → ℂ) :=
  if i=j then ![(delta i + delta o, delta i - delta o),
                (delta i, delta o), (delta o, delta i)]
  else ![(delta i,delta j), (0,0), (0,0)]

def weights {D : Type*} [DecidableEq D] (i j : D) : Fin 3 → ℂ :=
  if i=j then ![1,1,-1] else ![1,0,0]

theorem probes_recover (o i j : D) (A : Op D) :
    (∑ l, weights i j l * test (probes o i j l).1 A (probes o i j l).2) =
      coefficient o i j A := by
  by_cases eqn : i=j
  · subst j
    simp [weights, probes, coefficient, Fin.sum_univ_succ, test_difference, test_delta]
    ring
  · simp [weights, probes, coefficient, eqn, Fin.sum_univ_succ, test_delta]

theorem probes_incident (o i j : D) (nonbase : i ≠ o ∨ j ≠ o) (l : Fin 3) :
    test (probes o i j l).1 (1 : Op D) (probes o i j l).2 = 0 := by
  by_cases eqn : i=j
  · subst j
    have hi : i ≠ o := nonbase.elim id id
    fin_cases l <;> simp [probes, test_difference, test_delta, hi, Ne.symm hi]
  · fin_cases l
    · simp [probes, eqn, test_delta]
    · simp [probes, eqn, test]
    · simp [probes, eqn, test]

end Tomography

/-- A nonzero highest product *coefficient* supplies the incident row and
column tests. A term changing a spectator is required to have an identity
on at least one of the chosen active sites. No single functional or
nonzero scalar compression is assumed. -/
theorem highest_coefficient_rank [DecidableEq S] [DecidableEq D]
    [Fintype T] [DecidableEq T] (terms : Finset K) (c : K → ℂ)
    (A : K → S → Op D) (B : K → Op (Word T D)) (o : D) (i j : S → D)
    (nonbase : ∀ s, i s ≠ o ∨ j s ≠ o)
    (maximal : ∀ k ∈ terms, c k = 0 ∨ B k = 1 ∨ ∃ s, A k s = 1)
    (detected : (∑ k ∈ terms, c k * ∏ s, coefficient o (i s) (j s) (A k s)) ≠ 0) :
    (Fintype.card D)^(Fintype.card T) ≤
      (∑ k ∈ terms, c k • (tensor (A k) ⊗ₖ B k)).rank := by
  classical
  let u (l : S → Fin 3) (s : S) := (probes o (i s) (j s) (l s)).1
  let v (l : S → Fin 3) (s : S) := (probes o (i s) (j s) (l s)).2
  let response (l : S → Fin 3) := ∑ k ∈ terms, c k * ∏ s, test (u l s) (A k s) (v l s)
  obtain ⟨l, hl⟩ : ∃ l, response l ≠ 0 := by
    by_contra! none
    apply detected
    simp_rw [← probes_recover, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    have h := congrArg ((∏ s, weights (i s) (j s) (l s)) * ·) (none l)
    simp only [response, Finset.mul_sum, mul_zero, u, v] at h
    convert! h using 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  have good : ∀ k ∈ terms, c k = 0 ∨ B k = 1 ∨ ∃ s, test (u l s) (A k s) (v l s) = 0 := by
    intro k hk
    rcases maximal k hk with h | h | ⟨s,hs⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨s, by rw [hs]; exact probes_incident _ _ _ (nonbase s) _⟩)
  have h := rank_of_compression _ _ _ _ hl (compress_sum terms c A B (u l) (v l) good)
  simpa [Word, Fintype.card_fun] using h

section Canonical

variable [DecidableEq D] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- A basis label is a pair of coordinates. The reference diagonal label
designates identity; every other label designates its matrix unit. -/
def atom (o : D) (p : D × D) : Op D :=
  if p = (o,o) then 1 else fun x y => if p=(x,y) then 1 else 0

omit [Fintype D] in
private theorem coefficient_atom (o i j : D) (nonbase : (i,j) ≠ (o,o)) (p : D × D) :
    coefficient o i j (atom o p) = if p=(i,j) then 1 else 0 := by
  by_cases h : p=(o,o)
  · subst p
    simp [coefficient, atom, Matrix.one_apply, Ne.symm nonbase]
  · by_cases eqn : i=j
    · subst j; simp [coefficient, atom, h]
    · simp [coefficient, atom, h, eqn]

/-- The number of nonscalar labels in an elementary tensor. -/
def weight {I : Type*} [Fintype I] (o : D) (p : I → D × D) : ℕ :=
  (univ.filter fun i => p i ≠ (o,o)).card

omit [Fintype D] in
private theorem weight_eq_zero {I : Type*} [Fintype I] (o : D) (p : I → D × D) :
    weight o p = 0 ↔ p = fun _ => (o,o) := by
  classical
  simp [weight, Finset.filter_eq_empty_iff, funext_iff]

omit [Fintype D] in
private theorem tensor_one {I : Type*} [Fintype I] [DecidableEq I] :
    tensor (fun _ : I => (1 : Op D)) = 1 := by
  ext a b
  simp only [tensor, Matrix.one_apply, Fintype.prod_boole]
  simp [funext_iff]

/-- Direct rank bound for a sum of elementary operator strings in a
scalar/matrix-unit expansion. The two sets of sites have already been
reordered so that the specified nonzero degree-maximizing coefficient is
nonidentity on exactly the first set `S`. -/
theorem canonical_degree_rank (o : D) (h : S → D × D)
    (coeff : (S → D × D) × (T → D × D) → ℂ)
    (active : ∀ s, h s ≠ (o,o)) (nonzero : coeff (h, fun _ => (o,o)) ≠ 0)
    (degree : ∀ p, coeff p ≠ 0 → weight o p.1 + weight o p.2 ≤ Fintype.card S) :
    (Fintype.card D)^(Fintype.card T) ≤
      (∑ p, coeff p • (tensor (fun s => atom o (p.1 s)) ⊗ₖ tensor (fun t => atom o (p.2 t)))).rank := by
  classical
  have full (a : S → D × D) (ha : ∀ s, a s ≠ (o,o)) : weight o a = Fintype.card S := by
    simp [weight, ha]
  have trivial_right (p : (S → D × D) × (T → D × D)) (hp : coeff p ≠ 0)
      (ha : ∀ s, p.1 s ≠ (o,o)) : p.2 = fun _ => (o,o) := by
    have bd := degree p hp
    rw [full _ ha] at bd
    exact (weight_eq_zero _ _).mp (by omega)
  apply highest_coefficient_rank univ coeff (fun p s => atom o (p.1 s))
    (fun p => tensor (fun t => atom o (p.2 t))) o (fun s => (h s).1) (fun s => (h s).2)
  · intro s
    by_contra! he
    exact active s (Prod.ext he.1 he.2)
  · intro p _
    by_cases hp : coeff p = 0
    · exact Or.inl hp
    · right
      by_cases ha : ∀ s, p.1 s ≠ (o,o)
      · left
        have he := trivial_right p hp ha
        simp [he, atom, tensor_one]
      · push Not at ha
        obtain ⟨s, hs⟩ := ha
        exact Or.inr ⟨s, by simp [hs, atom]⟩
  · simp_rw [coefficient_atom _ _ _ (active _), Fintype.prod_boole]
    rw [Finset.sum_eq_single (h, fun _ => (o,o))]
    · simpa using nonzero
    · intro p _ hp
      by_cases ha : p.1 = h
      · by_cases hn : coeff p = 0
        · simp [hn]
        · have hr := trivial_right p hn (ha ▸ active)
          exact (hp (Prod.ext ha hr)).elim
      · have : ¬∀ s, p.1 s = h s := fun he => ha (funext he)
        simp [this]
    · simp

end Canonical

section General

variable {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq D]

/-- The local-operator expansion on an arbitrary finite set of sites. -/
def expansion (o : D) (c : (I → D × D) → ℂ) : Op (I → D) :=
  ∑ p, c p • tensor (fun i => atom o (p i))

/-- A nonzero local-operator expansion supported in degree at most `r`
has rank at least `d^(n-r)`. A maximal nonzero coefficient and its
active sites are chosen inside the proof. -/
theorem degree_rank (o : D) (c : (I → D × D) → ℂ) (r : ℕ)
    (hx : expansion o c ≠ 0) (degree : ∀ p, c p ≠ 0 → weight o p ≤ r) :
    (Fintype.card D)^(Fintype.card I-r) ≤ (expansion o c).rank := by
  classical
  let support := univ.filter (fun p => c p ≠ 0)
  have nonempty : support.Nonempty := by
    by_contra! h
    apply hx
    have z : ∀ p, c p = 0 := by simpa [support, Finset.filter_eq_empty_iff] using h
    simp [expansion, z]
  obtain ⟨top, htop, hmax⟩ := support.exists_max_image (weight o) nonempty
  have nz : c top ≠ 0 := (Finset.mem_filter.mp htop).2
  let P (i : I) := top i ≠ (o,o)
  let E := Equiv.piEquivPiSubtypeProd P (fun _ => D)
  let F := Equiv.piEquivPiSubtypeProd P (fun _ => D × D)
  have dimS : Fintype.card (Subtype P) = weight o top := by
    rw [Fintype.card_subtype]; rfl
  let h : Subtype P → D × D := fun i => top i
  have active (s : Subtype P) : h s ≠ (o,o) := s.property
  have topPair : F top = (h, fun _ => (o,o)) := by
    apply Prod.ext
    · rfl
    · funext s
      exact not_ne_iff.mp s.property
  have skey : c (F.symm (h, fun _ => (o,o))) ≠ 0 := by rwa [← topPair, F.symm_apply_apply]
  have cutdeg (p) (nzp : (c ∘ F.symm) p ≠ 0) :
      weight o p.1 + weight o p.2 ≤ Fintype.card (Subtype P) := by
    rw [← F.apply_symm_apply p]
    change weight o (fun (s : Subtype P) => F.symm p s) +
      weight o (fun (t : {i // ¬ P i}) => F.symm p t) ≤ _
    simp only [weight, Finset.card_filter]
    rw [Fintype.sum_subtype_add_sum_subtype P (fun i => if F.symm p i ≠ (o,o) then 1 else 0)]
    rw [dimS]
    simpa only [weight, Finset.card_filter] using hmax (F.symm p) (mem_filter.mpr ⟨mem_univ _, nzp⟩)
  have core := canonical_degree_rank o h (c ∘ F.symm) active skey cutdeg
  let X := expansion o c
  have operator :
      (∑ p, (c ∘ F.symm) p • (tensor (fun s => atom o (p.1 s)) ⊗ₖ tensor (fun t => atom o (p.2 t)))) =
      X.submatrix E.symm E.symm := by
    rw [← F.sum_comp]
    ext p q
    simp only [Matrix.submatrix_apply, X, expansion, Matrix.sum_apply, Function.comp_apply,
      Equiv.symm_apply_apply, Matrix.smul_apply, tensor]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    have ev₁ (z : (Subtype P → D) × ({i // ¬ P i} → D)) (s : Subtype P) :
        E.symm z s = z.1 s := by simp [E, Equiv.piEquivPiSubtypeProd, s.property]
    have ev₂ (z : (Subtype P → D) × ({i // ¬ P i} → D)) (s : {i // ¬ P i}) :
        E.symm z s = z.2 s := by simp [E, Equiv.piEquivPiSubtypeProd, s.property]
    simpa [F, ev₁, ev₂, tensor] using Fintype.prod_subtype_mul_prod_subtype P
      (fun i => atom o (a i) (E.symm p i) (E.symm q i))
  rw [operator, Matrix.rank_submatrix] at core
  have expBound : Fintype.card I-r ≤ Fintype.card {i // ¬ P i} := by
    rw [Fintype.card_subtype_compl, dimS]
    exact Nat.sub_le_sub_left (degree top nz) _
  exact (Nat.pow_le_pow_right (Fintype.card_pos_iff.mpr ⟨o⟩) expBound).trans core

end General

section Physical

variable {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq D]

private def localCoeff (o : D) (A : Op D) (p : D × D) : ℂ :=
  if p=(o,o) then A o o else coefficient o p.1 p.2 A

omit [Fintype D] in
private theorem identity_coeff (o : D) (p : D × D) (hp : p ≠ (o,o)) :
    localCoeff o (1 : Op D) p = 0 := by
  obtain ⟨i,j⟩ := p
  simp only [localCoeff, if_neg hp, coefficient]
  by_cases h : i=j <;> simp [h]

private theorem local_expand (o : D) (A : Op D) (x y : D) :
    (∑ p, localCoeff o A p * atom o p x y) = A x y := by
  classical
  have term (p : D × D) :
      localCoeff o A p * atom o p x y =
      (if p=(o,o) then A o o * (1 : Op D) x y else 0) +
      (if p=(x,y) then (if (x,y)=(o,o) then 0 else coefficient o x y A) else 0) := by
    by_cases h : p=(o,o) <;> by_cases k : p=(x,y)
    · simp [h, ← k, atom, localCoeff]
    · rw [if_pos h, if_neg k, add_zero, h]
      simp [atom, localCoeff]
    · subst p; simp [h, atom, localCoeff]
    · simp [h, k, atom, localCoeff]
  simp_rw [term, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : x=y
  · subst y
    by_cases hx : x=o <;> simp [hx, coefficient]
  · have xy : (x,y) ≠ (o,o) := by rintro ⟨⟩; exact h rfl
    simp [h, xy, coefficient]

/-- Rank bound for an actual finite sum of tensor products of ordinary
local complex matrices. Each summand with nonzero scalar coefficient may
differ from the identity on at most `r` sites. -/
theorem tensor_sum_rank (o : D) (terms : Finset K) (c : K → ℂ) (A : K → I → Op D) (r : ℕ)
    (deg : ∀ k ∈ terms, c k ≠ 0 → (univ.filter (fun i => A k i ≠ 1)).card ≤ r)
    (nonzero : (∑ k ∈ terms, c k • tensor (A k)) ≠ 0) :
    (Fintype.card D)^(Fintype.card I-r) ≤ (∑ k ∈ terms, c k • tensor (A k)).rank := by
  classical
  let coeff (p : I → D × D) := ∑ k ∈ terms, c k * ∏ i, localCoeff o (A k i) (p i)
  have expansion_eq : expansion o coeff = ∑ k ∈ terms, c k • tensor (A k) := by
    ext x y
    simp only [expansion, coeff, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      tensor, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp_rw [mul_assoc, ← Finset.prod_mul_distrib]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i (p : D × D) => localCoeff o (A k i) p * atom o p (x i) (y i))]
    simp only [local_expand]
  rw [← expansion_eq] at nonzero ⊢
  apply degree_rank o coeff r nonzero
  intro p hcp
  obtain ⟨k,hk,hkp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcp
  have hc : c k ≠ 0 := left_ne_zero_of_mul hkp
  have coeff_ne : ∀ i, localCoeff o (A k i) (p i) ≠ 0 := by
    intro i hi
    have hz : (∏ j, localCoeff o (A k j) (p j)) = 0 := Finset.prod_eq_zero (mem_univ i) hi
    exact hkp (by simp [hz])
  apply le_trans (b := (univ.filter (fun i => A k i ≠ 1)).card) _ (deg k hk hc)
  apply Finset.card_le_card
  intro i hi
  have hp := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨mem_univ _, fun he => coeff_ne i (by rw [he]; exact identity_coeff o _ hp)⟩

end Physical

end WernerLocalDegree
