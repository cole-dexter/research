import Mathlib

/-! # Finite Weyr mass and scalar bounds for the local-flag reduction

The finite families below encode Weyr multiplicities; the estimate does not
require them to be sorted. The real quadratic lemmas use scalar inputs from
the flag activator's rank-two determinant and trace estimates.
-/

namespace WernerFlag

open Finset

/-- Sharp overlap of two mass lists of total at most `d`, with every
individual mass strictly smaller than `d`. -/
theorem weyr_mass_bound {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (d : ℕ)
    (hd : 2 ≤ d) (ha : ∑ i ∈ s, a i ≤ d) (hb : ∑ i ∈ s, b i ≤ d)
    (ca : ∀ i ∈ s, a i < d) (cb : ∀ i ∈ s, b i < d) :
    ∑ i ∈ s, a i * b i ≤ (d - 1)^2 + 1 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d-2, by omega⟩
  change ∑ i ∈ s, a i * b i ≤ (n+1)^2 + 1
  by_cases high : ∃ i ∈ s, a i = n+1
  · obtain ⟨i, hi, hai⟩ := high
    have rest : ∑ j ∈ s.erase i, a j ≤ 1 := by
      have eqn := s.sum_erase_add a hi
      omega
    have dot_rest : ∑ j ∈ s.erase i, a j * b j ≤ ∑ j ∈ s.erase i, b j := by
      apply sum_le_sum
      intro j hj
      have one : a j ≤ 1 := (single_le_sum (fun k _ => Nat.zero_le (a k)) hj).trans rest
      simpa using Nat.mul_le_mul_right (b j) one
    have b_rest : (∑ j ∈ s.erase i, b j) + b i ≤ n+2 := by
      rwa [s.sum_erase_add b hi]
    have bi : b i ≤ n+1 := by have := cb i hi; omega
    rw [← s.sum_erase_add (fun j => a j * b j) hi, hai]
    calc
      _ ≤ (∑ j ∈ s.erase i, b j) + (n+1) * b i := Nat.add_le_add_right dot_rest _
      _ = ((∑ j ∈ s.erase i, b j) + b i) + n * b i := by ring
      _ ≤ (n+2) + n*(n+1) := Nat.add_le_add b_rest (Nat.mul_le_mul_left n bi)
      _ = (n+1)^2 + 1 := by ring
  · have small : ∀ i ∈ s, a i ≤ n := by
      intro i hi
      have bound := ca i hi
      have ne : a i ≠ n+1 := fun h => high ⟨i, hi, h⟩
      omega
    calc
      _ ≤ ∑ i ∈ s, n * b i := sum_le_sum fun i hi => Nat.mul_le_mul_right _ (small i hi)
      _ = n * ∑ i ∈ s, b i := (mul_sum ..).symm
      _ ≤ n*(n+2) := Nat.mul_le_mul_left _ hb
      _ ≤ (n+1)^2 + 1 := by nlinarith

/-- The same estimate on a literal list of paired masses, retaining
multiplicity when the same pair occurs several times. -/
theorem weyr_list_bound (l : List (ℕ × ℕ)) (d : ℕ) (hd : 2 ≤ d)
    (ha : (l.map Prod.fst).sum ≤ d) (hb : (l.map Prod.snd).sum ≤ d)
    (cap : ∀ z ∈ l, z.1 < d ∧ z.2 < d) :
    (l.map fun z => z.1*z.2).sum ≤ (d-1)^2 + 1 := by
  have expand (f : ℕ × ℕ → ℕ) : (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    rfl
  rw [expand] at ha hb ⊢
  exact weyr_mass_bound univ (fun i : Fin l.length => l[i].1)
    (fun i : Fin l.length => l[i].2) d hd ha hb
    (fun i _ => (cap _ (List.getElem_mem i.isLt)).1)
    (fun i _ => (cap _ (List.getElem_mem i.isLt)).2)

/-- The aligned lists `[d−1,1]` realize the bound for each `d ≥ 2`. -/
theorem weyr_mass_sharp (d : ℕ) (hd : 2 ≤ d) :
    ∃ a : Fin 2 → ℕ, (∑ i, a i) = d ∧ (∀ i, a i < d) ∧
      ∑ i, a i * a i = (d-1)^2 + 1 := by
  refine ⟨![d-1, 1], ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]; omega
  · intro i; fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_two, sq]

/-- The scalar lower bound for the activator. The hypotheses record the
singular values `d ≥ b`, trace estimate `t ≤ d+b`, rank-two determinant
estimate `a*b ≤ x*y`, and real part of the mixed term. -/
theorem flag_form_lower (g β r θ L a t b d x y c : ℝ)
    (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hL : 0 ≤ L)
    (ht : 0 ≤ t) (hbd : b ≤ d) (htrace : t ≤ d+b)
    (hrank : a*b ≤ x*y) (hcross : -(a*t) ≤ c) :
    g*a^2 + β*((t-b)^2+b^2) + r*t^2 - 2*θ*a*t + 2*L*a*b ≤
      g*a^2 + β*(d^2+b^2) + r*t^2 + 2*θ*c + L*(x^2+y^2) := by
  have square := mul_nonneg (show 0 ≤ d-(t-b) by linarith) (show 0 ≤ d+(t-b) by linarith)
  have h₁ := mul_nonneg hβ (show 0 ≤ d^2-(t-b)^2 by nlinarith)
  have h₂ := mul_nonneg hθ (show 0 ≤ c+a*t by linarith)
  have h₃ := mul_nonneg hL (show 0 ≤ x^2+y^2-2*a*b by nlinarith [sq_nonneg (x-y)])
  linarith

/-- Completing the square in the remaining three real amplitudes. -/
theorem flag_sos (g β r θ L a t b : ℝ) (h : β+r ≠ 0) :
    g*a^2 + β*((t-b)^2+b^2) + r*t^2 - 2*θ*a*t + 2*L*a*b =
    (β+r)*(t-(θ*a+β*b)/(β+r))^2 +
    (g-θ^2/(β+r))*a^2 + (2*β-β^2/(β+r))*b^2 + (2*L-2*θ*β/(β+r))*a*b := by
  field_simp
  ring

theorem first_activator_sos (a t b : ℝ) :
    8*a^2 + ((t-b)^2+b^2) + t^2 - (15/2)*a*t + 8*a*b =
    2*(t-15*a/8-b/2)^2 + (31/32)*a^2 + (3/2)*b^2 + (17/4)*a*b := by ring

theorem second_activator_sos (a t b : ℝ) :
    (20/3)*a^2 + ((t-b)^2+b^2) + (2/3)*t^2 - (13/2)*a*t + 10*a*b =
    (5/3)*(t-39*a/20-3*b/5)^2 + (79/240)*a^2 + (7/5)*b^2 + (61/10)*a*b := by ring

/-- Product estimates in the eigenbasis of the Alice filter bound the
singlet expectation. Here `p,q` are the eigenvalues and `u,v` the two
diagonal entries of the Bob metric in that basis. -/
theorem singlet_product_bound (p q u v m : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 ≤ m) (h₁ : m ≤ p*u) (h₂ : m ≤ q*v) :
    m ≤ (p*v+q*u)/2 := by
  have h := mul_le_mul h₁ h₂ hm (mul_nonneg hp hu)
  apply (sq_le_sq₀ hm (by positivity)).mp
  nlinarith [sq_nonneg (p*v-q*u)]

/-- The normalized first helper's separated product and singlet values
imply the operator-norm distance bound once the two Lipschitz estimates
and the single-filter inequality are supplied. -/
theorem first_filter_distance (m w ε : ℝ) (physical : m ≤ 8*w)
    (product_distance : 17/249 - ε ≤ m) (singlet_distance : w ≤ 1/249 + ε) :
    1/249 ≤ ε := by linarith

end WernerFlag
