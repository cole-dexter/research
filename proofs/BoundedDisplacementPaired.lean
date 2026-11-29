import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The paired matching transfer for bounded-displacement derangements, its
transposition quotient and its integral characteristic recurrence.
Co-authors and owners are Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/
namespace BoundedDisplacement.Paired

open Finset
open scoped BigOperators

abbrev Mask (k : ℕ) := Finset (Fin k)
abbrev Level (k : ℕ) (j : Fin (k+1)) := {s : Mask k // s.card = j.val}
abbrev State (k : ℕ) := Σ j : Fin (k+1), Level k j × Level k j
abbrev Orbit (k : ℕ) := Σ j : Fin (k+1), Sym2 (Level k j)

def swapped {k : ℕ} (s : State k) : State k := ⟨s.1,s.2.swap⟩

def project {k : ℕ} (s : State k) : Orbit k := ⟨s.1,Sym2.mk s.2.1 s.2.2⟩

def boundary (k : ℕ) : State k := ⟨0,⟨∅,rfl⟩,⟨∅,rfl⟩⟩

/-- A mask stores ages from zero (most recently revealed) through k−1.
An old vertex can be matched to the new vertex or retained at age a+1.
An unmatched new vertex is inserted at age zero. -/
def maskMove {k : ℕ} (src : Mask k) (consume : Option (Fin k)) (insertNew : Bool)
    (dest : Mask k) : Prop :=
  (∀ a, consume = some a → a ∈ src) ∧
  (∀ a ∈ src, consume ≠ some a → a.val+1 < k) ∧
  (insertNew = true → 0 < k) ∧
  ∀ b : Fin k, b ∈ dest ↔ (b.val=0 ∧ insertNew=true) ∨
    ∃ a ∈ src, consume ≠ some a ∧ b.val=a.val+1

/-- A choice matches the new column to an old row and the new row to an old
column. There is no option to match the two newly revealed vertices together. -/
def allowed {k : ℕ} (s t : State k) (c : Option (Fin k) × Option (Fin k)) : Prop :=
  maskMove s.2.1.val c.1 c.2.isNone t.2.1.val ∧
  maskMove s.2.2.val c.2 c.1.isNone t.2.2.val

abbrev Move {k : ℕ} (s t : State k) :=
  {c : Option (Fin k) × Option (Fin k) // allowed s t c}

noncomputable def weight {k : ℕ} (s t : State k) : ℕ := Nat.card (Move s t)

def swapMove {k : ℕ} (s t : State k) : Move s t ≃ Move (swapped s) (swapped t) where
  toFun c := ⟨c.1.swap,⟨c.2.2,c.2.1⟩⟩
  invFun c := ⟨c.1.swap,⟨c.2.2,c.2.1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem weight_swap {k : ℕ} (s t : State k) :
    weight (swapped s) (swapped t) = weight s t := (Nat.card_congr (swapMove s t)).symm

@[simp] theorem project_swap {k : ℕ} (s : State k) : project (swapped s) = project s := by
  obtain ⟨j,a,b⟩ := s
  exact congrArg (Sigma.mk j) Sym2.eq_swap

@[simp] theorem project_eq_boundary {k : ℕ} (s : State k) :
    project s = project (boundary k) ↔ s = boundary k := by
  constructor
  · intro h
    obtain ⟨j,⟨a,ha⟩,⟨b,hb⟩⟩ := s
    have hj : j = 0 := congrArg Sigma.fst h
    subst j
    have ea : a = ∅ := Finset.card_eq_zero.mp ha
    have eb : b = ∅ := Finset.card_eq_zero.mp hb
    subst a; subst b; rfl
  · rintro rfl; rfl

/-- Count transposition orbits by cardinality of the unmatched masks. -/
theorem orbit_card (k : ℕ) : Fintype.card (Orbit k) = ((2*k).choose k + 2^k)/2 := by
  have hc (j : Fin (k+1)) : 2*Fintype.card (Sym2 (Level k j)) =
      (k.choose j.val)^2 + k.choose j.val := by
    have hsym : Fintype.card (Sym2 (Level k j)) =
        (Fintype.card (Level k j)+1).choose 2 := Finset.card_sym2 _
    rw [hsym, show Fintype.card (Level k j)=k.choose j.val by
      simp [Level]]
    have formula := Nat.add_one_mul_choose_eq (k.choose j.val) 1
    simp only [Nat.reduceAdd, Nat.choose_one_right] at formula
    grind
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hc i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => k.choose i ^ 2), Fin.sum_univ_eq_sum_range (fun i => k.choose i),
    Nat.sum_range_choose_sq, Nat.sum_range_choose] at hsum
  rw [Fintype.card_sigma]; omega

private def swapEquiv (k : ℕ) : State k ≃ State k where
  toFun := swapped
  invFun := swapped
  left_inv _ := rfl
  right_inv _ := rfl

/-- Total multiplicity from one ordered state into a target orbit. -/
noncomputable def orbitWeight {k : ℕ} (s : State k) (u : Orbit k) : ℤ :=
  ∑ t : State k, if project t=u then (weight s t : ℤ) else 0

@[simp] theorem orbitWeight_swap {k : ℕ} (s : State k) (u : Orbit k) :
    orbitWeight (swapped s) u = orbitWeight s u := by
  classical
  unfold orbitWeight
  apply Fintype.sum_equiv (swapEquiv k)
  intro t
  change (if project t = u then (weight (swapped s) t : ℤ) else 0) =
    (if project (swapped t) = u then (weight s (swapped t) : ℤ) else 0)
  have h := weight_swap s (swapped t)
  change weight (swapped s) t = weight s (swapped t) at h
  simp only [h, project_swap]

/-- Quotient transfer indexed by unordered pairs of unmatched masks. -/
noncomputable def transferMatrix (k : ℕ) : Matrix (Orbit k) (Orbit k) ℤ :=
  fun src dest => Sym2.lift
    ⟨fun a b => orbitWeight (⟨src.1,a,b⟩ : State k) dest, fun a b =>
      (orbitWeight_swap (⟨src.1,a,b⟩ : State k) dest).symm⟩ src.2

@[simp] theorem transferMatrix_project {k : ℕ} (s : State k) (u : Orbit k) :
    transferMatrix k (project s) u = orbitWeight s u := rfl

/-- Number of legal walks returning to the empty pair. -/
noncomputable def pairedCount (k : ℕ) : ℕ → State k → ℕ
  | 0, s => if s = boundary k then 1 else 0
  | n+1, s => ∑ t : State k, weight s t * pairedCount k n t

theorem pairedCount_matrix (k n : ℕ) (s : State k) :
    (pairedCount k n s : ℤ) = ((transferMatrix k)^n) (project s) (project (boundary k)) := by
  classical
  induction n generalizing s with
  | zero => simp [pairedCount, Matrix.one_apply]
  | succ n ih =>
    rw [pairedCount, Nat.cast_sum, pow_succ', Matrix.mul_apply]
    simp only [Nat.cast_mul, ih, transferMatrix_project, orbitWeight, Finset.sum_mul,
      ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp

/-- A path records each oriented move choice as well as its destination. -/
def Walk (k : ℕ) : ℕ → State k → Type
  | 0, s => PLift (s = boundary k)
  | n+1, s => Σ t : State k, Move s t × Walk k n t

instance walkFinite (k n : ℕ) (s : State k) : Finite (Walk k n s) := by
  induction n generalizing s with
  | zero => unfold Walk; infer_instance
  | succ n ih =>
    change Finite (Σ t : State k, Move s t × Walk k n t)
    let (t : State k) : Finite (Walk k n t) := ih t
    infer_instance

theorem pairedCount_eq_card_walk (k n : ℕ) (s : State k) :
    pairedCount k n s = Nat.card (Walk k n s) := by
  classical
  induction n generalizing s with
  | zero =>
    by_cases h : s = boundary k
    · subst s
      simp [pairedCount, Walk, Nat.card_eq_fintype_card]
    · simp [pairedCount, Walk, h, Nat.card_eq_fintype_card]
  | succ n ih =>
    change (∑ t : State k, weight s t * pairedCount k n t) =
      Nat.card (Σ t : State k, Move s t × Walk k n t)
    rw [Nat.card_sigma]
    simp [weight, ih, Nat.card_prod]

/-- Exact integral characteristic recurrence for the concrete paired transfer,
with degree (binomial(2k,k)+2^k)/2, valid from the first term. -/
theorem pairedCount_recurrence (k : ℕ) :
    ∃ p : Polynomial ℤ, p.Monic ∧ p.natDegree=((2*k).choose k+2^k)/2 ∧
      ∀ n : ℕ, ∑ i ∈ Finset.range (p.natDegree+1),
        p.coeff i * (pairedCount k (n+i) (boundary k) : ℤ) = 0 := by
  classical
  let M := transferMatrix k
  refine ⟨M.charpoly, M.charpoly_monic, M.charpoly_natDegree_eq_dim.trans (orbit_card k), ?_⟩
  intro n
  have h := congrArg (fun A : Matrix (Orbit k) (Orbit k) ℤ =>
    (M^n * A) (project (boundary k)) (project (boundary k))) M.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum] at h
  simp only [Matrix.sum_apply, Matrix.mul_zero, Matrix.zero_apply] at h
  simp only [Algebra.mul_smul_comm, ← pow_add, Matrix.smul_apply] at h
  simp only [zsmul_eq_mul, Int.cast_id] at h
  simpa only [pairedCount_matrix, M] using h

/-- A time-indexed paired walk. After its declared length all records are empty. -/
structure Trace (k n : ℕ) (s : State k) where
  state : ℕ → State k
  source : state 0 = s
  future : ∀ i, n ≤ i → state i = boundary k
  choice : ℕ → Option (Fin k) × Option (Fin k)
  pastEnd : ∀ i, n ≤ i → choice i = (none,none)
  legal : ∀ i, i < n → allowed (state i) (state (i+1)) (choice i)

/-- The move at time t consumes the vertex born at time i. -/
def Takes {k : ℕ} (consume : ℕ → Option (Fin k)) (t i : ℕ) : Prop :=
  ∃ a : Fin k, consume t = some a ∧ i + a.val + 1 = t

/-- Row i and column j are matched, witnessed at the later birth time. -/
def Incident {k n : ℕ} (tr : Trace k n (boundary k)) (i j : Fin n) : Prop :=
  Takes (fun t => (tr.choice t).1) j.val i.val ∨
  Takes (fun t => (tr.choice t).2) i.val j.val

@[ext] theorem Trace.ext_data {k n : ℕ} {s : State k} {x y : Trace k n s}
    (hs : x.state = y.state) (hc : x.choice = y.choice) : x = y := by
  cases x; cases y; congr

private theorem maskMove_determines_target {k : ℕ} {s t u : Mask k}
    {c : Option (Fin k)} {b : Bool} (ht : maskMove s c b t) (hu : maskMove s c b u) :
    t = u := Finset.ext fun a => (ht.2.2.2 a).trans (hu.2.2.2 a).symm

private theorem allowed_determines_target {k : ℕ} {s t u : State k}
    {c : Option (Fin k) × Option (Fin k)} (ht : allowed s t c) (hu : allowed s u c) :
    t = u := by
  have hr := maskMove_determines_target ht.1 hu.1
  have hc := maskMove_determines_target ht.2 hu.2
  obtain ⟨i,⟨a,ha⟩,⟨b,hb⟩⟩ := t
  obtain ⟨j,⟨x,hx⟩,⟨y,hy⟩⟩ := u
  change a = x at hr
  change b = y at hc
  subst x; subst y
  have hij : i = j := Fin.ext (ha.symm.trans hx)
  subst j; rfl

/-- Once the starting state and move choices are fixed, every mask is determined. -/
theorem trace_ext_choices {k n : ℕ} {s : State k} {tr tr' : Trace k n s}
    (eqChoice : tr.choice = tr'.choice) : tr = tr' := by
  apply Trace.ext_data _ eqChoice
  funext i
  induction i with
  | zero => exact tr.source.trans tr'.source.symm
  | succ i ih =>
    by_cases h : i<n
    · have ht := tr.legal i h
      rw [ih, eqChoice] at ht
      exact allowed_determines_target ht (tr'.legal i h)
    · exact (tr.future (i+1) (by omega)).trans (tr'.future (i+1) (by omega)).symm

private def traceZero (k : ℕ) (s : State k) : Trace k 0 s ≃ PLift (s=boundary k) where
  toFun x := ⟨x.source.symm.trans (x.future 0 (by omega))⟩
  invFun h := {
    state := fun _ => boundary k
    source := h.down.symm
    future := fun _ _ => rfl
    choice := fun _ => (none,none)
    pastEnd := fun _ _ => rfl
    legal := fun i hi => by omega }
  left_inv x := by
    apply Trace.ext_data <;> funext i
    · exact (x.future i (by omega)).symm
    · exact (x.pastEnd i (by omega)).symm
  right_inv _ := rfl

private def traceStep (k n : ℕ) (s : State k) :
    Trace k (n+1) s ≃ Σ t : State k, Move s t × Trace k n t where
  toFun x :=
    ⟨x.state 1, ⟨x.choice 0, by simpa only [x.source] using x.legal 0 (by omega)⟩,
    { state := fun i => x.state (i+1)
      source := rfl
      future := fun i hi => x.future (i+1) (by omega)
      choice := fun i => x.choice (i+1)
      pastEnd := fun i hi => x.pastEnd (i+1) (by omega)
      legal := fun i hi => x.legal (i+1) (by omega) }⟩
  invFun := fun ⟨_, c, x⟩ =>
    { state := fun | 0 => s | i+1 => x.state i
      source := rfl
      future := fun i hi => by cases i with
        | zero => omega
        | succ i => exact x.future i (by omega)
      choice := fun | 0 => c.val | i+1 => x.choice i
      pastEnd := fun i hi => by cases i with
        | zero => omega
        | succ i => exact x.pastEnd i (by omega)
      legal := fun i hi => by cases i with
        | zero => simpa [x.source] using c.property
        | succ i => exact x.legal i (by omega) }
  left_inv x := by
    apply Trace.ext_data <;> funext i
    · cases i with
      | zero => exact x.source.symm
      | succ i => rfl
    · cases i <;> rfl
  right_inv := by
    rintro ⟨t,c,x⟩
    obtain ⟨state,hs,future,choice,pastEnd,legal⟩ := x
    subst t
    rfl

/-- Lists of oriented moves read recursively and complete time-indexed traces
are equivalent, including the empty path and its terminal condition. -/
def walkTraceEquiv (k : ℕ) : (n : ℕ) → (s : State k) → Walk k n s ≃ Trace k n s
  | 0, s => (traceZero k s).symm
  | n+1, s => (Equiv.sigmaCongrRight fun t : State k =>
      Equiv.prodCongr (Equiv.refl (Move s t)) (walkTraceEquiv k n t)).trans (traceStep k n s).symm

theorem pairedCount_eq_card_trace (k n : ℕ) (s : State k) :
    pairedCount k n s = Nat.card (Trace k n s) :=
  (pairedCount_eq_card_walk k n s).trans (Nat.card_congr (walkTraceEquiv k n s))

end BoundedDisplacement.Paired
