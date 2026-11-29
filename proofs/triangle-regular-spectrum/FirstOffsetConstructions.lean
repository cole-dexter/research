import FirstOffsetDouble
import FirstOffsetCocktail
import FirstOffsetExistence

/-! Sufficiency of both divisibility conditions at the first positive offset.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.FirstOffset
open SimpleGraph

private theorem choose2 (n : ℕ) : 2*n.choose 2+n=n*n := by
  cases n with
  | zero => decide
  | succ m =>
    have h := Nat.add_one_mul_choose_eq m 1
    simp only [Nat.choose_one_right] at h
    nlinarith only [h]

theorem first_offset_prism_family (u v : ℕ) :
    let d := (u+1)*(v+1)
    let c := (u+1).choose 2 * (v+1)^2
    Realized (d+1) c ∧ 2*((d+1).choose 2-c) = d*(v+2) := by
  let d := (u+1)*(v+1)
  let c := (u+1).choose 2 * (v+1)^2
  refine ⟨realize _ (double_parameters _ (balanced_turan_parameters u v)),?_⟩
  have eq := congrArg (·*(v+1)^2) (choose2 (u+1))
  have eq' : 2*(d+1).choose 2 = 2*c+d*(v+2) := by
    dsimp only [c,d]
    nlinarith only [choose2 ((u+1)*(v+1)+1),eq]
  change 2*((d+1).choose 2-c)=d*(v+2)
  omega

theorem first_offset_construct (r k c : ℕ) (hr : 2≤r) (hk : 2≤k)
    (center : 2*(r.choose 2-c)+k=r*k)
    (divisibility : k-1 ∣ r-1 ∨ Even k ∧ k+2 ∣ r-1) : Realized r c := by
  have delta : 0 < r.choose 2-c := by nlinarith [Nat.mul_le_mul hk hr]
  obtain h|⟨ev,h⟩ := divisibility
  · obtain ⟨m,hm⟩ := h
    have mp : 1≤m := by
      by_contra! hz
      have eq : m=0 := by omega
      rw [eq,Nat.mul_zero] at hm
      omega
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le' mp
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le' hk
    subst m k
    have hs : v+2-1=v+1 := by omega
    rw [hs] at hm
    have er : r=(u+1)*(v+1)+1 := by rw [Nat.mul_comm] at hm; omega
    subst r
    obtain ⟨good,eq⟩ := first_offset_prism_family u v
    have prod : ((u+1)*(v+1)+1)*(v+2)=(u+1)*(v+1)*(v+2)+(v+2) := by ring
    rw [prod] at center
    have hc : c=(u+1).choose 2*(v+1)^2 := by omega
    rwa [hc]
  · obtain ⟨p,hp⟩ := ev
    have pos : 0<p := by omega
    obtain ⟨m,hm⟩ := h
    have mp : 0<m := by
      by_contra! hz
      have eq : m=0 := by omega
      rw [eq,Nat.mul_zero] at hm
      omega
    have eqk : k=2*p := by omega
    have er : r=m*((p+1)*2)+1 := by
      rw [eqk,Nat.mul_comm] at hm
      rw [show 2*p+2=(p+1)*2 by ring] at hm
      omega
    have good := realize _ (cocktail_first_offset m p mp pos)
    rw [eqk,er] at center
    rw [er] at delta ⊢
    have eq : c=(m*((p+1)*2)+1).choose 2-m*((p+1)*2)*p := by
      have mul : (m*((p+1)*2)+1)*(2*p)=2*(m*((p+1)*2)*p)+2*p := by ring
      omega
    rwa [eq]

end TriangleRegular.FirstOffset
