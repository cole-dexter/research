import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace FlipGraph

/-- Quantitative choices for the multipartite construction. The assumptions on the
slack are the large-slack range of the two-color flip problem. -/
theorem large_slack_parameters (b r δ : ℕ) (hb : 3≤b) (hr : b<r)
    (hlarge : 2*b≤δ) (hδ : 2*δ≤b*b) :
    ∃ m k t : ℕ, 0<m ∧ 0<k ∧ 4≤t ∧ Even t ∧ b≤(t-1)*m ∧
      (t-1)*m-b < 2*m ∧ r≤k*m ∧ b*(m-1+((t-1)*m-b))≤2*δ ∧
      2*k*t*m*(b+1+2*δ) ≤ 48*r*(b+1)^2 := by
  let m := δ/(2*b)
  have bm : (2*b)*m≤δ := Nat.mul_div_le ..
  have mpos : 0<m := Nat.div_pos hlarge (by omega)
  have drem := Nat.mod_add_div δ (2*b)
  have dlt := Nat.mod_lt δ (show 0<2*b by omega)
  have four : 4*m≤b := by
    apply Nat.le_of_mul_le_mul_left (c:=b)
    · nlinarith only [bm,hδ]
    · omega
  have dm : δ≤4*b*m := by
    change δ%(2*b)+(2*b)*m=δ at drem
    have bpos := Nat.mul_le_mul_left (2*b) (show 1≤m by omega)
    nlinarith only [drem,dlt,bpos]
  let k := r/m+1
  have kpos : 0<k := Nat.succ_pos _
  have krange : r≤k*m ∧ k*m≤r+m := by
    have e := Nat.mod_add_div r m
    have l := Nat.mod_lt r mpos
    have e' : r%m+(r/m)*m=r := by simpa [Nat.mul_comm] using e
    dsimp [k]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  let u := (b-1)/m
  let t := 2*((u+1)/2+1)
  have urange : u*m<b ∧ b≤(u+1)*m := by
    have e := Nat.mod_add_div (b-1) m
    have l := Nat.mod_lt (b-1) mpos
    have e' : (b-1)%m+u*m=b-1 := by simpa [u,Nat.mul_comm] using e
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have bounds : u+2≤t ∧ t≤u+3 := by dsimp [t]; omega
  have trange : b≤(t-1)*m ∧ (t-1)*m<b+2*m ∧ t*m≤b+3*m := by
    obtain ⟨tl,tu⟩ := bounds
    obtain ⟨ul,uu⟩ := urange
    have a := Nat.mul_le_mul_right m (show u+1≤t-1 by omega)
    have c := Nat.mul_le_mul_right m (show t-1≤u+2 by exact (Nat.sub_le_sub_right tu 1))
    have e := Nat.mul_le_mul_right m tu
    simp only [Nat.add_mul,Nat.one_mul] at a c e uu
    omega
  have t4 : 4≤t := by
    by_contra! h
    have z := Nat.mul_le_mul_right m (show t-1≤2 by omega)
    have htm := trange.1
    omega
  let d := (t-1)*m-b
  have dsmall : d<2*m := by
    have h := trange.2.1
    dsimp [d]
    omega
  have cost : b*(m-1+d)≤2*δ := by
    have hz := Nat.mul_le_mul_left b (show m-1+d≤3*m by omega)
    nlinarith only [bm,hz]
  refine ⟨m,k,t,mpos,kpos,t4,⟨(u+1)/2+1,by dsimp [t]; omega⟩,
    trange.1,dsmall,krange.1,cost,?_⟩
  have smallK : 4*(k*m)≤5*r := by have h := krange.2; omega
  have smallT : 4*(t*m)≤7*b := by have h := trange.2.2; omega
  have prod := Nat.mul_le_mul smallK smallT
  let N := 2*k*t*m
  have NM : 8*(N*m)≤35*r*b := by dsimp [N]; nlinarith only [prod]
  have denom : 3*(b+1+2*δ)≤8*δ := by omega
  have scale : 3*(N*(b+1+2*δ))≤140*r*b*b := calc
    _ = N*(3*(b+1+2*δ)) := by ring
    _ ≤ N*(8*δ) := Nat.mul_le_mul_left _ denom
    _ ≤ N*(8*(4*b*m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dm)
    _ = (8*(N*m))*(4*b) := by ring
    _ ≤ (35*r*b)*(4*b) := Nat.mul_le_mul_right _ NM
    _ = _ := by ring
  have sq : b*b≤(b+1)^2 := by nlinarith
  have mulsq := Nat.mul_le_mul_left (140*r) sq
  change N*(b+1+2*δ)≤48*r*(b+1)^2
  nlinarith only [scale,mulsq,Nat.zero_le (r*(b+1)^2)]

/-- Small slack is covered by the cyclic clique construction. -/
theorem small_slack_order (b r δ : ℕ) (_hb : 3≤b) (hr : b<r) (hδ : δ<2*b) :
    (r+1)*(b+1)*(b+1+2*δ) ≤ 48*r*(b+1)^2 := by
  have hl : b+1+2*δ≤5*(b+1) := by omega
  have hprod := Nat.mul_le_mul (show r+1≤2*r by omega) hl
  have h := Nat.mul_le_mul_right (b+1) hprod
  nlinarith only [h,Nat.zero_le (r*(b+1)^2)]

end FlipGraph
