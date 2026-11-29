import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Ring

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace Lozenge
open Polynomial

def fiveNumerator {A : Type*} [Ring A] (x : A) : A :=
  (x-3)*(x+3)*(27*x^8-135*x^7-387*x^6+2835*x^5-168*x^4-18732*x^3+
    19568*x^2+36992*x-56320)

def sixNumerator {A : Type*} [Ring A] (x : A) : A :=
  81*x^12-486*x^11-2835*x^10+21870*x^9+26775*x^8-384786*x^7+
    131751*x^6+3275730*x^5-3798716*x^4-13254088*x^3+
    22481984*x^2+19678080*x-42024960

/-- The factored expression in Mathar's Conjecture 1. -/
noncomputable def fivePoly : ℚ[X] := C (3/1280 : ℚ) * fiveNumerator X

/-- The binomial expression in Mathar's Conjecture 2, expanded. The printed
expansion omits the plus sign before its linear term. -/
noncomputable def sixPoly : ℚ[X] := C (1/5120 : ℚ) * sixNumerator X

theorem fivePoly_eval (x : ℚ) : fivePoly.eval x = (3/1280)*fiveNumerator x := by
  simp [fivePoly,fiveNumerator]

theorem sixPoly_eval (x : ℚ) : sixPoly.eval x = (1/5120)*sixNumerator x := by
  simp [sixPoly,sixNumerator]

theorem fivePoly_degree : fivePoly.natDegree = 10 := by
  unfold fivePoly fiveNumerator
  compute_degree!

theorem sixPoly_degree : sixPoly.natDegree = 12 := by
  unfold sixPoly sixNumerator
  compute_degree!

/-- Eleven five-lozenge counts in increasing order of side length, starting at four. -/
def fiveTable : List ℤ := [630,36894,515970,3836439,19662060,78536358,261985815,762098799,1990014156,4761037260,10594451901]

/-- Thirteen six-lozenge counts in increasing order of side length, starting at five. -/
def sixTable : List ℤ := [69242,2139120,26841853,204334715,1124301411,4914087052,
  18070041680,58055896449,167316709165,440911546295,1077784772922,2471192536150,5361479044355]

theorem fiveTable_checked (i : Fin 11) :
    fivePoly.eval ((4+i.val : ℕ):ℚ) = (fiveTable[i.val]'i.isLt : ℚ) := by
  rw [fivePoly_eval]
  revert i
  decide +kernel

theorem sixTable_checked (i : Fin 13) :
    sixPoly.eval ((5+i.val : ℕ):ℚ) = (sixTable[i.val]'i.isLt : ℚ) := by
  rw [sixPoly_eval]
  revert i
  decide +kernel

/-- Agreement on d+1 distinct consecutive integers determines a rational
polynomial of degree at most d. -/
theorem eq_on_grid {d : ℕ} (start : ℕ) {p q : ℚ[X]} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (h : ∀ i : Fin (d+1),
      p.eval ((start+i.val : ℕ):ℚ) = q.eval ((start+i.val : ℕ):ℚ)) : p=q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q (f := fun i : Fin (d+1) => ((start+i.val : ℕ):ℚ)) _ h
  · simp only [Fintype.card_fin]
    omega
  · intro i j he
    change ((start+i.val : ℕ):ℚ) = ((start+j.val : ℕ):ℚ) at he
    exact Fin.ext (Nat.add_left_cancel (Nat.cast_injective he))

theorem fivePoly_unique (p : ℚ[X]) (hp : p.natDegree ≤ 10)
    (h : ∀ i : Fin 11, p.eval ((4+i.val : ℕ):ℚ) = (fiveTable[i.val]'i.isLt : ℚ)) :
    p = fivePoly :=
  eq_on_grid 4 hp (le_of_eq fivePoly_degree) (fun i => (h i).trans (fiveTable_checked i).symm)

theorem sixPoly_unique (p : ℚ[X]) (hp : p.natDegree ≤ 12)
    (h : ∀ i : Fin 13, p.eval ((5+i.val : ℕ):ℚ) = (sixTable[i.val]'i.isLt : ℚ)) :
    p = sixPoly :=
  eq_on_grid 5 hp (le_of_eq sixPoly_degree) (fun i => (h i).trans (sixTable_checked i).symm)

/-- The number of internal unit edges of a triangle of side n. -/
def interiorEdges (n : ℕ) : ℕ := 3*n.choose 2

private def falling (k : ℕ) (x : ℚ) : ℚ :=
  match k with
  | 0 => 1
  | k+1 => falling k x * (x-k)

private theorem choose_falling (n k : ℕ) :
    (n.choose k : ℚ) = falling k (n:ℚ) / k.factorial := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  congr 1
  induction k with
  | zero => simp [falling]
  | succ k ih => rw [descPochhammer_succ_eval,falling,ih]

private theorem edges_eq (n : ℕ) : (interiorEdges n : ℚ) = 3*((n:ℚ)*((n:ℚ)-1)/2) := by
  simp only [interiorEdges,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_choose_two]

private theorem two_le_edges {n : ℕ} (hn : 2≤n) : 2 ≤ interiorEdges n := by
  have h := Nat.choose_le_choose 2 hn
  change 1≤n.choose 2 at h
  unfold interiorEdges
  omega

/-- The first, binomial-coefficient form of equation (123). -/
theorem fivePoly_choose {n : ℕ} (hn : 3≤n) :
    fivePoly.eval (n:ℚ) = ((interiorEdges n).choose 5 : ℚ) -
      (3*((n:ℚ)-1)^2*((interiorEdges n-2).choose 3 : ℚ) -
      (4704-3102*(n:ℚ)+1845*(n:ℚ)^3-2031*(n:ℚ)^2+60*(n:ℚ)^4-315*(n:ℚ)^5+63*(n:ℚ)^6)/4) := by
  rw [fivePoly_eval, choose_falling, choose_falling, Nat.cast_sub (two_le_edges (by omega)), edges_eq]
  norm_num [fiveNumerator,falling,Nat.factorial]
  ring

/-- The unambiguous, binomial-coefficient form of equation (124). -/
theorem sixPoly_choose {n : ℕ} (hn : 3≤n) :
    sixPoly.eval (n:ℚ) = ((interiorEdges n).choose 6 : ℚ) -
      (3*((n:ℚ)-1)^2*((interiorEdges n-2).choose 4 : ℚ) -
      (-131088+61472*(n:ℚ)-41206*(n:ℚ)^3+69420*(n:ℚ)^2-90*(n:ℚ)^6-
        918*(n:ℚ)^7+153*(n:ℚ)^8-10851*(n:ℚ)^4+9828*(n:ℚ)^5)/16) := by
  rw [sixPoly_eval, choose_falling, choose_falling, Nat.cast_sub (two_le_edges (by omega)), edges_eq]
  norm_num [sixNumerator,falling,Nat.factorial]
  ring

/-- The endpoint cases immediately preceding the two interpolation grids. -/
theorem endpoints : fivePoly.eval 3 = 0 ∧ sixPoly.eval 4 = 187 := by
  rw [fivePoly_eval,sixPoly_eval]
  decide +kernel

end Lozenge
