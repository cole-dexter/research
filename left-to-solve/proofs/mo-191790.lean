import OMAStatements.S_mo_191790

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex

namespace ChernAux

-- Translation by d removes exactly d elements from a cofinite stable set.
lemma shifted_count (S : Set ℕ) (d : ℕ) (hfin : Sᶜ.Finite)
    (hsub : (fun x : ℕ => d + x) '' S ⊆ S) :
    (S \ ((fun x : ℕ => d + x) '' S)).Finite ∧
    (S \ ((fun x : ℕ => d + x) '' S)).ncard = d := by
  let f : ℕ → ℕ := fun x => d + x
  have hi : Function.Injective f := fun _ _ h => Nat.add_left_cancel h
  have hsplit : (f '' S)ᶜ = Set.Iio d ∪ f '' Sᶜ := by
    ext x
    constructor
    · intro hx
      rcases lt_or_ge x d with h | h
      · exact Or.inl h
      · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h
        exact Or.inr ⟨y, fun hy => hx ⟨y, hy, rfl⟩, rfl⟩
    · rintro (h | ⟨y, hy, rfl⟩) ⟨z, hz, he⟩
      · change x < d at h
        change d + z = x at he
        omega
      · exact hy (hi he ▸ hz)
  have hd : Disjoint (Set.Iio d) (f '' Sᶜ) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨x, _, rfl⟩
    exact (Nat.not_lt.mpr (Nat.le_add_right d x)) h
  have hfc : (f '' S)ᶜ.Finite := by
    rw [hsplit]
    exact (Set.finite_Iio d).union (hfin.image f)
  have hcount : (f '' S)ᶜ.ncard = d + Sᶜ.ncard := by
    rw [hsplit, Set.ncard_union_eq hd (Set.finite_Iio d) (hfin.image f),
      Set.ncard_Iio_nat, Set.ncard_image_of_injective _ hi]
  have hrest : (f '' S)ᶜ \ Sᶜ = S \ (f '' S) := by
    ext
    simp [and_comm]
  have h := Set.ncard_sdiff_add_ncard_of_subset (Set.compl_subset_compl.mpr hsub) hfc
  rw [hrest, hcount] at h
  exact ⟨hrest ▸ hfc.sdiff, Nat.add_right_cancel h⟩

lemma cofinite_triple (a b c : ℕ) (hg : Nat.gcd (Nat.gcd a b) c = 1) :
    {x : ℕ | ∃ i j k : ℕ, x = a * i + b * j + c * k}ᶜ.Finite := by
  let S : Set ℕ := {a, b, c}
  have h1 : Nat.setGcd S ∣ Nat.gcd (Nat.gcd a b) c := by
    apply Nat.dvd_gcd
    · apply Nat.dvd_gcd
      · exact Nat.setGcd_dvd_of_mem (by simp [S])
      · exact Nat.setGcd_dvd_of_mem (by simp [S])
    · exact Nat.setGcd_dvd_of_mem (by simp [S])
  rw [hg] at h1
  obtain ⟨n, hn⟩ := Nat.exists_mem_closure_of_ge S
  refine (Set.finite_Iio n).subset ?_
  intro x hx
  change x < n
  apply lt_of_not_ge
  intro h
  apply hx
  have hmem := hn x h (h1.trans (one_dvd x))
  change ∃ i j k : ℕ, x = a * i + b * j + c * k
  clear hx h
  induction hmem using AddSubmonoid.closure_induction with
  | mem y hy =>
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨0, 0, 1, by simp⟩
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨i, j, k, rfl⟩ := ihx
    obtain ⟨l, m, p, rfl⟩ := ihy
    exact ⟨i + l, j + m, k + p, by ring⟩

end ChernAux

open OMA.S_mo_191790
namespace ChernAux

private lemma mono_shift {a b c t : ℕ} (hab : a < b) (hbc : b < c) :
    exponents a b c t ⊆
      (fun x : ℕ => a*t + x) '' exponents a (b-a) (c-a) 0 := by
  rintro x ⟨i,j,k,h,rfl⟩
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  refine ⟨a*r + (b-a)*j + (c-a)*k, ⟨r,j,k, Nat.zero_le _,rfl⟩, ?_⟩
  have e := congrArg (fun z => a*z) hr
  have f := congrArg (fun z => z*j) (Nat.sub_add_cancel hab.le)
  have g := congrArg (fun z => z*k) (Nat.sub_add_cancel (hab.trans hbc).le)
  linarith

private lemma contain {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    exponents a b c 0 ⊆ exponents a (b-a) (c-a) 0 := by
  intro x hx
  obtain ⟨y,hy,h⟩ := mono_shift hab hbc hx
  simp only [Nat.mul_zero, Nat.zero_add] at h
  exact h ▸ hy

-- Reduce the two other multiplicities modulo a, moving the excess to the first.
private lemma normalizeTriple {a b c x : ℕ} (ha : 0 < a)
    (hx : x ∈ exponents a b c 0) :
    ∃ i j k : ℕ, j < a ∧ k < a ∧ x = a*i + b*j + c*k := by
  obtain ⟨i,j,k,_,rfl⟩ := hx
  refine ⟨i+b*(j/a)+c*(k/a),j%a,k%a,Nat.mod_lt _ ha,Nat.mod_lt _ ha,?_⟩
  calc
    _ = a*i + b*(j%a+a*(j/a)) + c*(k%a+a*(k/a)) := by
      rw [Nat.mod_add_div,Nat.mod_add_div]
    _ = _ := by ring

private lemma liftTriple {a b c x i j k : ℕ} (hab : a < b) (hbc : b < c)
    (hx : x = a*i + (b-a)*j + (c-a)*k) (t : ℕ) (h : j+k ≤ t+i) :
    a*t+x ∈ exponents a b c t := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  refine ⟨r,j,k,by omega,?_⟩
  have e := congrArg (fun z => a*z) hr
  have f := congrArg (fun z => z*j) (Nat.sub_add_cancel hab.le)
  have g := congrArg (fun z => z*k) (Nat.sub_add_cancel (hab.trans hbc).le)
  linarith

-- After 2a factors the exponent set is a translate of the enlarged semigroup.
private lemma exact_shift {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (t : ℕ) (ht : 2*a ≤ t) :
    exponents a b c t = (fun x : ℕ => a*t + x) '' exponents a (b-a) (c-a) 0 := by
  refine Set.Subset.antisymm (mono_shift hab hbc) ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,j,k,hj,hk,he⟩ := normalizeTriple ha hx
  exact liftTriple hab hbc he t (by omega)

-- A large enough exponent in the enlarged semigroup was already in the original.
private lemma bounded_gap {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    exponents a (b-a) (c-a) 0 \ exponents a b c 0 ⊆ Set.Iio (2*a*c) := by
  rintro x ⟨hx,hn⟩
  obtain ⟨i,j,k,hj,hk,he⟩ := normalizeTriple ha hx
  have hi : i < j + k := by
    by_contra! h
    exact hn (by simpa using liftTriple hab hbc he 0 (by omega))
  have h1 := Nat.mul_lt_mul_of_pos_left hi ha
  have h2 := Nat.mul_le_mul_right j hbc.le
  have h3 := Nat.mul_lt_mul_of_pos_right (show j+k < 2*a by omega) (show 0<c by omega)
  have h4 := congrArg (fun z => z*j) (Nat.sub_add_cancel hab.le)
  have h5 := congrArg (fun z => z*k) (Nat.sub_add_cancel (hab.trans hbc).le)
  change x < 2*a*c
  linarith

private lemma proj_eq (a b c L : ℕ) :
    projected a b c L = (Set.Iio L ∩ exponents a b c 0).ncard := by
  simp [projected, exponents, Set.inter_def]

private lemma gap_count {S T : Set ℕ} {L : ℕ} (hst : S ⊆ T)
    (hb : T \ S ⊆ Set.Iio L) :
    (T \ S).ncard + (Set.Iio L ∩ S).ncard = (Set.Iio L ∩ T).ncard := by
  have h : Set.Iio L ∩ S ⊆ Set.Iio L ∩ T := Set.inter_subset_inter_right _ hst
  have eq : (Set.Iio L ∩ T) \ (Set.Iio L ∩ S) = T \ S := by
    ext x
    constructor
    · rintro ⟨⟨hx,ht⟩,hn⟩
      exact ⟨ht,fun hs => hn ⟨hx,hs⟩⟩
    · rintro ⟨ht,hn⟩
      exact ⟨⟨hb ⟨ht,hn⟩,ht⟩,fun m => hn m.2⟩
  exact eq ▸ Set.ncard_sdiff_add_ncard_of_subset h ((Set.finite_Iio _).inter_of_left _)

private lemma bits {a c w : ℕ} (h : a < c) (hw : c < 2 ^ w) :
    2*a*c < 2^(2*w+1) := by
  rw [pow_succ, two_mul w, pow_add]
  calc
    2*a*c = a*c*2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_lt_of_lt (h.trans hw) hw) (by decide)

end ChernAux
open ChernAux

theorem OMA.solution : type_of% @OMA.S_mo_191790.main := by
  intro a b c ha hab hbc hg L P Q
  let S := exponents a b c 0
  let T := exponents a (b-a) (c-a) 0
  have hst : S ⊆ T := contain hab hbc
  have hb : T \ S ⊆ Set.Iio L := bounded_gap ha hab hbc
  have ep : P = (Set.Iio L ∩ T).ncard := proj_eq _ _ _ _
  have eq : Q = (Set.Iio L ∩ S).ncard := proj_eq _ _ _ _
  have hgap : (T \ S).ncard + Q = P := by
    rw [ep, eq]
    exact gap_count hst hb
  have hp : P ≤ L := by
    rw [ep]
    simpa using Set.ncard_le_ncard (show Set.Iio L ∩ T ⊆ Set.Iio L from
      Set.inter_subset_left) (Set.finite_Iio L)
  refine ⟨by omega,hp,fun w hw => bits (hab.trans hbc) hw,?_⟩
  intro t ht
  have hs : Sᶜ.Finite := by
    simpa [S,exponents] using cofinite_triple a b c hg
  have hf : Tᶜ.Finite := hs.subset (Set.compl_subset_compl.mpr hst)
  let K := exponents a b c t
  have hk : K ⊆ S := by
    rintro x ⟨i,j,k,_,he⟩
    exact ⟨i,j,k,Nat.zero_le _,he⟩
  have e : K = (fun x : ℕ => a*t+x) '' T := exact_shift ha hab hbc t ht
  have htot : (T \ K).Finite ∧ (T \ K).ncard = a*t := by
    rw [e]
    exact shifted_count T _ hf (e ▸ (hk.trans hst))
  have hk' : T \ S ⊆ T \ K := Set.sdiff_subset_sdiff_right hk
  have he : (T \ K) \ (T \ S) = S \ K := by
    ext x
    change (x ∈ T ∧ x ∉ K) ∧ ¬(x ∈ T ∧ x ∉ S) ↔ x ∈ S ∧ x ∉ K
    have h := @hst x
    tauto
  have hn := Set.ncard_sdiff_add_ncard_of_subset hk' htot.1
  rw [he, htot.2] at hn
  refine ⟨htot.1.subset (Set.sdiff_subset_sdiff_left hst),?_⟩
  change (S \ K).ncard + (P - Q) = a*t
  omega
