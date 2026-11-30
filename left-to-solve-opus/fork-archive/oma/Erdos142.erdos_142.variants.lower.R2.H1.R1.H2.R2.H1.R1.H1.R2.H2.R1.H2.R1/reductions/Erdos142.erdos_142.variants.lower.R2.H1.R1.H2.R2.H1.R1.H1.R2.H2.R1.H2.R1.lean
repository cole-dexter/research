import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1

/-! A classical first-nonzero-ternary-digit coloring confines triples to residue cells.
A shift along the largest congruence classes bounds each cell by half the shell.
Only the two families with high internal midpoint or endpoint incidence survive
the bounded-degree counting estimate of Wanless and Wood, Theorem 2. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1_H2_R1
open Finset Filter
open scoped Classical

/-- Color the points with many symmetric pairs in their own annulus. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
    S ⊆ Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 → N < S.card^2 →
    N^2 < ((S.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d})).card*S.card^2 →
    let k := (N/S.card).sqrt+1
    ∀ j : ℕ, let T := S ∩ Ioc (2*2^j) (4*2^j)
      k^3*(k+1) < 2*((T.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d})).card →
      ∀ (b level : ℕ) (c : Fin 2), let U := T.filter (fun x => (x+b+1) % 3^(level+1)=(c.val+1)*3^level)
        2*U.card ≤ T.card →
        let E := (U.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d})
        let mid := fun (x : ℕ) (e : Finset ℕ) => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d} ∧ x=a+d
        let V := U.filter (fun x => k^2 < (E.filter (mid x)).card)
        ∃ c : ℕ → ℕ, (∀ x ∈ V, c x < K*k) ∧
          ∀ a d : ℕ, 0 < d → a∈V → a+d∈V → a+2*d∈V →
            c a=c (a+d) → c (a+d)=c (a+2*d) → False

/-- Color the remaining points with many triples through an endpoint. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
    S ⊆ Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 → N < S.card^2 →
    N^2 < ((S.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d})).card*S.card^2 →
    let k := (N/S.card).sqrt+1
    ∀ j : ℕ, let T := S ∩ Ioc (2*2^j) (4*2^j)
      k^3*(k+1) < 2*((T.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d})).card →
      ∀ (b level : ℕ) (c : Fin 2), let U := T.filter (fun x => (x+b+1) % 3^(level+1)=(c.val+1)*3^level)
        2*U.card ≤ T.card →
        let E := (U.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d})
        let mid := fun (x : ℕ) (e : Finset ℕ) => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d} ∧ x=a+d
        let V := U.filter (fun x => (E.filter (mid x)).card ≤ k^2 ∧
          k^2 < (E.filter (fun e => x∈e ∧ ¬mid x e)).card)
        ∃ c : ℕ → ℕ, (∀ x ∈ V, c x < K*k) ∧
          ∀ a d : ℕ, 0 < d → a∈V → a+d∈V → a+2*d∈V →
            c a=c (a+d) → c (a+d)=c (a+2*d) → False

theorem ternary_unit_cases {n : ℕ} (hn : 0 < n) :
    (n / 3^(padicValNat 3 n))%3=1 ∨ (n / 3^(padicValNat 3 n))%3=2 := by
  let p := 3 ^ padicValNat 3 n
  have hprod : p * (n / p) = n := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hunit : ¬3 ∣ n / p := by
    rintro ⟨t, ht⟩
    apply pow_succ_padicValNat_not_dvd (p:=3) hn.ne'
    refine ⟨t, ?_⟩
    rw [pow_succ]
    change n = (p*3)*t
    calc n = p*(n/p) := hprod.symm
         _ = (p*3)*t := by rw [ht,Nat.mul_assoc]
  change (n/p)%3=1 ∨ (n/p)%3=2
  omega

theorem ternary_tag (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hxy : (a/3^(padicValNat 3 a))%3=((a+d)/3^(padicValNat 3 (a+d)))%3)
    (hyz : ((a+d)/3^(padicValNat 3 (a+d)))%3=
      ((a+2*d)/3^(padicValNat 3 (a+2*d)))%3) :
    padicValNat 3 a=padicValNat 3 (a+d) ∧
    padicValNat 3 (a+d)=padicValNat 3 (a+2*d) := by
  let unit (n : ℕ) := (n / 3^padicValNat 3 n)%3
  have val_three {x : ℕ} (hx : 0 < x) :
      padicValNat 3 (3*x)=padicValNat 3 x+1 := by
    rw [padicValNat.mul (by decide) hx.ne',padicValNat_self]
    omega
  have unit_three {x : ℕ} (hx : 0 < x) : unit (3*x)=unit x := by
    dsimp only [unit]
    rw [val_three hx,pow_succ,mul_comm (3^padicValNat 3 x) 3,
      Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]
  have valzero {x : ℕ} (hx : x%3≠0) : padicValNat 3 x=0 :=
    padicValNat.eq_zero_of_not_dvd (by omega)
  have digit (x : ℕ) : x%3=0 ∨ x%3=unit x := by
    by_cases hh : x%3=0
    · exact Or.inl hh
    · exact Or.inr (by simp [unit,valzero hh])
  let rec core (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (hap : x+z=2*y) (hu : unit x=unit y) (hv : unit y=unit z) :
      padicValNat 3 x=padicValNat 3 y ∧ padicValNat 3 y=padicValNat 3 z := by
    have dx := digit x
    have dy := digit y
    have dz := digit z
    have poss : unit x=1 ∨ unit x=2 := ternary_unit_cases hx
    by_cases hh : x%3=0
    · have hyz0 : y%3=0 ∧ z%3=0 := by omega
      obtain ⟨u,rfl⟩ : ∃u,x=3*u := ⟨x/3,by omega⟩
      obtain ⟨v,rfl⟩ : ∃v,y=3*v := ⟨y/3,by omega⟩
      obtain ⟨w,rfl⟩ : ∃w,z=3*w := ⟨z/3,by omega⟩
      have u0 : 0 < u := by omega
      have v0 : 0 < v := by omega
      have w0 : 0 < w := by omega
      rw [unit_three u0,unit_three v0] at hu
      rw [unit_three v0,unit_three w0] at hv
      have result := core u v w u0 v0 w0 (by omega) hu hv
      simpa only [val_three u0,val_three v0,val_three w0,Nat.add_right_cancel_iff] using result
    · have hyz0 : y%3≠0 ∧ z%3≠0 := by omega
      simp [valzero hh,valzero hyz0.1,valzero hyz0.2]
  termination_by x
  decreasing_by omega
  exact core a (a+d) (a+2*d) ha (by omega) (by omega) (by omega) hxy hyz



/-- For every base at least two, one translate balances every nonzero leading
digit class at every base-adic level against half the size of the original set. -/
theorem balanced_nonzero_digits (T : Finset ℕ) (two : 2≤T.card) (p : ℕ) (base : 2≤p) :
    ∃ b : ℕ, ∀ r d : ℕ, 0 < d → d < p →
      2*(T.filter (fun x => (x+b+1) % p^(r+1)=d*p^r)).card≤T.card := by
  classical
  let bucket (b r d : ℕ) := T.filter (fun x => (x+b+1)%p^(r+1)=d*p^r)
  have finiteDepth (m : ℕ) : ∃ b : ℕ, ∀ r < m, ∀ d, 0 < d → d < p →
      2*(bucket b r d).card≤T.card := by
    induction m with
    | zero => exact ⟨0,by simp⟩
    | succ m ih =>
      obtain ⟨b,prev⟩ := ih
      by_cases allSmall : ∀ d, 0 < d → d < p → 2*(bucket b m d).card≤T.card
      · refine ⟨b,fun r hr => ?_⟩
        obtain h|rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr)
        · exact prev r h
        · exact allSmall
      push Not at allSmall
      obtain ⟨j,jpos,jlt,heavy⟩ := allSmall
      let w := (p-j)*p^m
      refine ⟨b+w,fun r hr d hd hdp => ?_⟩
      have ar (x : ℕ) : x+(b+w)+1=(x+b+1)+w := by omega
      obtain h|he := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr)
      · have dw : p^(r+1)∣w := (pow_dvd_pow p (by omega : r+1 ≤ m)).trans (Nat.dvd_mul_left _ _)
        have eq : bucket (b+w) r d=bucket b r d := by
          apply filter_congr
          intro x _
          rw [ar]
          have zz := Nat.ModEq.add_left (x+b+1) (Nat.modEq_zero_iff_dvd.mpr dw)
          change (x+b+1+w)%p^(r+1)=(x+b+1+0)%p^(r+1) at zz
          rw [zz,add_zero]
        rw [eq]
        exact prev r h d hd hdp
      · subst r
        have dis : Disjoint (bucket b m j) (bucket (b+w) m d) := by
          apply disjoint_left.mpr
          intro x hx hy
          have left := (mem_filter.mp hx).2
          have right := (mem_filter.mp hy).2
          change (x+b+1)%p^(m+1)=j*p^m at left
          change (x+(b+w)+1)%p^(m+1)=d*p^m at right
          have clear : j*p^m+w=p^(m+1) := by
            dsimp [w]
            rw [←Nat.add_mul,Nat.add_sub_of_le jlt.le,pow_succ,mul_comm]
          rw [ar,←Nat.mod_add_mod,left,clear,Nat.mod_self] at right
          exact (Nat.ne_of_lt (Nat.mul_pos hd (Nat.pow_pos (by omega : 0 < p)))) right
        have cap : (bucket b m j).card+(bucket (b+w) m d).card≤T.card := by
          rw [←card_union_of_disjoint dis]
          exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
        omega
  let m := T.sup id+1
  obtain ⟨b,hm⟩ := finiteDepth m
  refine ⟨b,fun r d hd hdp => ?_⟩
  by_cases h : r < m
  · exact hm r h d hd hdp
  have single : (bucket b r d).card≤1 := by
    rw [card_le_one]
    intro x hx y hy
    have small (t : ℕ) (ht : t∈bucket b r d) : t < p^(r+1) := by
      have lt : t < m := Nat.lt_succ_of_le (le_sup (f:=id) (mem_filter.mp ht).1)
      exact (show t < r+1 by omega).trans (Nat.lt_pow_self (by omega))
    have same : x+(b+1) ≡ y+(b+1) [MOD p^(r+1)] := by
      have xx := (mem_filter.mp hx).2
      have yy := (mem_filter.mp hy).2
      change (x+b+1)%p^(r+1)=d*p^r at xx
      change (y+b+1)%p^(r+1)=d*p^r at yy
      simpa only [Nat.ModEq,add_assoc] using xx.trans yy.symm
    exact (Nat.ModEq.add_right_cancel' (b+1) same).eq_of_lt_of_lt (small _ hx) (small _ hy)
  change 2*(bucket b r d).card≤T.card
  omega

theorem balanced_ternary_annuli (T : Finset ℕ) (two : 2≤T.card) :
    ∃ b : ℕ, ∀ r d : ℕ, (d=1 ∨ d=2) →
      2*(T.filter (fun x => (x+b+1) % (3^(r+1))=d*3^r)).card≤T.card := by
  obtain ⟨b,h⟩ := balanced_nonzero_digits T two 3 (by decide)
  exact ⟨b,fun r d hd => h r d (by omega) (by omega)⟩

/- The finite three-uniform counting lemma is by Wanless and Wood, Theorem 2.
We adapt the counting constants in the Lean proof from open-math-agents PR 41871 by maz777. -/
private theorem color_triples {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (k : ℕ) (hk : 0 < k)
    (three : ∀ e ∈ E, e.card = 3)
    (degree : ∀ x : V, (E.filter (fun e => x ∈ e)).card ≤ 2*k^2) :
    ∃ c : V → Fin (3*k), ∀ e ∈ E, ¬ ∃ a, ∀ v ∈ e, c v = a := by
  classical
  let C := Fin (3*k)
  let mono (e : Finset V) (c : V → C) := ∃ a, ∀ v ∈ e, c v = a
  let P (S : Finset V) := univ.filter (fun c : V → C => ∀ e ∈ E, e ⊆ S → ¬ mono e c)
  have memP {S : Finset V} {c : V → C} :
      c ∈ P S ↔ ∀ e ∈ E, e ⊆ S → ¬ mono e c := by simp [P]
  have subP {S T : Finset V} (h : T ⊆ S) : P S ⊆ P T :=
    fun _ hc => memP.mpr (fun e he heT => memP.mp hc e he (heT.trans h))
  have growth (S : Finset V) : ∀ x ∈ S, (P (S.erase x)).card ≤ 3*(P S).card := by
    induction S using Finset.strongInductionOn
    rename_i S ih
    intro x hx
    let T := S.erase x
    let I := E.filter (fun e => x ∈ e ∧ e ⊆ S)
    let bad (e : Finset V) := (P T).filter (mono e)
    have perEdge (e : Finset V) (he : e ∈ I) : (3*k^2)*(bad e).card ≤ (P T).card := by
      obtain ⟨hE,hxE,hS⟩ := mem_filter.mp he
      have hpair : (e.erase x).card = 2 := by rw [card_erase_of_mem hxE, three e hE]
      obtain ⟨y,z,hyz,hyzEq⟩ := card_eq_two.mp hpair
      have hy : y ∈ e.erase x := by rw [hyzEq]; simp
      have hz : z ∈ e.erase x := by rw [hyzEq]; simp
      obtain ⟨hyx,hye⟩ := mem_erase.mp hy
      obtain ⟨hzx,hze⟩ := mem_erase.mp hz
      have hyT : y ∈ T := mem_erase.mpr ⟨hyx,hS hye⟩
      let changeTwo (p : (V → C) × (C × C)) :=
        Function.update (Function.update p.1 x p.2.1) y p.2.2
      have unchanged (p : (V → C) × (C × C)) (v : V) (hvx : v ≠ x) (hvy : v ≠ y) :
          changeTwo p v = p.1 v := by simp [changeTwo, Function.update_of_ne, hvx, hvy]
      have maps : Set.MapsTo changeTwo ((bad e ×ˢ (univ : Finset (C × C))) : Finset _)
          (P (T.erase y)) := by
        intro p hp
        have hold := (mem_filter.mp (mem_product.mp hp).1).1
        apply memP.mpr
        intro edge hedge hsubset hm
        apply memP.mp hold edge hedge (hsubset.trans (erase_subset ..))
        obtain ⟨a,ha⟩ := hm
        refine ⟨a,fun v hv => ?_⟩
        obtain ⟨hvy,hvT⟩ := mem_erase.mp (hsubset hv)
        have hvx := (mem_erase.mp hvT).1
        rw [← unchanged p v hvx hvy]
        exact ha v hv
      have inj : Set.InjOn changeTwo ((bad e ×ˢ (univ : Finset (C × C))) : Finset _) := by
        intro p hp q hq heq
        obtain ⟨a,ha⟩ := (mem_filter.mp (mem_product.mp hp).1).2
        obtain ⟨b,hb⟩ := (mem_filter.mp (mem_product.mp hq).1).2
        have same : a = b := by
          simpa [unchanged p z hzx hyz.symm, unchanged q z hzx hyz.symm, ha z hze, hb z hze]
            using congrFun heq z
        apply Prod.ext
        · funext v
          by_cases vx : v = x
          · subst v; exact (ha x hxE).trans (same.trans (hb x hxE).symm)
          by_cases vy : v = y
          · subst v; exact (ha y hye).trans (same.trans (hb y hye).symm)
          simpa [unchanged p v vx vy, unchanged q v vx vy] using congrFun heq v
        · apply Prod.ext
          · simpa [changeTwo,Function.update_of_ne hyx.symm] using congrFun heq x
          · simpa [changeTwo] using congrFun heq y
      have count := card_le_card_of_injOn changeTwo maps inj
      have count' : (bad e).card * ((3*k)*(3*k)) ≤ (P (T.erase y)).card := by
        simpa [C] using count
      have shrink := ih T (erase_ssubset hx) y hyT
      nlinarith only [count',shrink]
    have lost : P T \ P S ⊆ I.biUnion bad := by
      intro c hc
      obtain ⟨hcT,hcS⟩ := mem_sdiff.mp hc
      have hnot := mt memP.mpr hcS
      push Not at hnot
      obtain ⟨e,he,hes,hm⟩ := hnot
      have hxe : x ∈ e := by
        by_contra h
        exact (memP.mp hcT e he (fun v hv => mem_erase.mpr
          ⟨fun hvx => h (hvx ▸ hv),hes hv⟩)) hm
      exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hxe,hes⟩,mem_filter.mpr ⟨hcT,hm⟩⟩
    have hi : I.card ≤ 2*k^2 := (card_mono (show I ⊆ E.filter (fun e => x ∈ e) from
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)).trans (degree x)
    have mass : (3*k^2)*(P T \ P S).card ≤ 2*k^2*(P T).card := calc
      _ ≤ (3*k^2) * ∑ e ∈ I, (bad e).card :=
        Nat.mul_le_mul_left _ ((card_mono lost).trans (card_biUnion_le ..))
      _ = ∑ e ∈ I, (3*k^2)*(bad e).card := Finset.mul_sum ..
      _ ≤ ∑ _e ∈ I, (P T).card := sum_le_sum perEdge
      _ = I.card * (P T).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hi
    have lostBound : 3*(P T \ P S).card ≤ 2*(P T).card := by
      apply Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using mass) (show 0 < k^2 by positivity)

    have hsub : P S ⊆ P T := subP (erase_subset ..)
    have hdiff := card_sdiff_add_card_eq_card hsub
    change (P T).card ≤ 3*(P S).card
    omega
  have pos (S : Finset V) : 0 < (P S).card := by
    induction S using Finset.induction_on with
    | empty =>
      apply card_pos.mpr
      refine ⟨fun _ => ⟨0,by omega⟩, memP.mpr ?_⟩
      intro e he hsub
      have := three e he
      simp_all
    | @insert x S hx ih =>
      have h := growth (insert x S) x (mem_insert_self ..)
      rw [erase_insert hx] at h
      omega
  obtain ⟨c,hc⟩ := card_pos.mp (pos univ)
  exact ⟨c,fun e he => memP.mp hc e he (subset_univ _)⟩

private theorem exists_coloring_on {V : Type*} [DecidableEq V] (U : Finset V)
    (E : Finset (Finset V)) (k : ℕ) (hk : 0 < k)
    (uniform : ∀ e ∈ E, e.card = 3) (support : ∀ e ∈ E, e ⊆ U)
    (degree : ∀ x ∈ U, (E.filter (fun e => x ∈ e)).card ≤ 2*k^2)
    (finite : ∀ F : Finset (Finset ↥U), (∀ e ∈ F, e.card = 3) →
      (∀ x : ↥U, (F.filter (fun e => x ∈ e)).card ≤ 2*k^2) →
      ∃ c : ↥U → Fin (3*k), ∀ e ∈ F, ¬ ∃ a, ∀ v ∈ e, c v = a) :
    ∃ c : V → Fin (3*k), ∀ e ∈ E, ¬ ∃ a, ∀ v ∈ e, c v = a := by
  classical
  let lift (e : Finset V) : Finset ↥U := e.subtype (· ∈ U)
  let F := E.image lift
  have three : ∀ e ∈ F, e.card = 3 := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    have h := Finset.subtype_map_of_mem (p:=(· ∈ U)) (fun _ hx => support e he hx)
    have h' := congrArg Finset.card h
    simpa [lift,uniform e he] using h'
  have deg : ∀ x : ↥U, (F.filter (fun e => x ∈ e)).card ≤ 2*k^2 := by
    intro x
    let I := E.filter (fun e => x.val ∈ e)
    have sub : F.filter (fun e => x ∈ e) ⊆ I.image lift := by
      intro d hd
      obtain ⟨hF,hx⟩ := mem_filter.mp hd
      obtain ⟨e,he,rfl⟩ := mem_image.mp hF
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,mem_subtype.mp hx⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (degree _ x.property))
  obtain ⟨c,proper⟩ := finite F three deg
  let f (x : V) : Fin (3*k) := if h : x ∈ U then c ⟨x,h⟩ else ⟨0,by omega⟩
  refine ⟨f,?_⟩
  intro e he mono
  obtain ⟨a,ha⟩ := mono
  apply proper (lift e) (mem_image_of_mem _ he)
  refine ⟨a,fun v hv => ?_⟩
  simpa [f,v.property] using ha v.val (mem_subtype.mp hv)

private theorem sparse_ap_palette (V : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (degree : ∀ x∈V, (((V.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d})).filter
      (fun e => x∈e)).card ≤ 2*k^2) :
    ∃ c : ℕ→Fin (3*k), ∀ a d : ℕ, 0 < d → a∈V → a+d∈V → a+2*d∈V →
      c a=c (a+d) → c (a+d)=c (a+2*d) → False := by
  classical
  let E := (V.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d})
  obtain ⟨c,hc⟩ := exists_coloring_on V E k hk
    (fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2)
    (fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).1) degree
    (fun F unif deg => color_triples F k hk unif deg)
  refine ⟨c,?_⟩
  intro a d hd ha hb hz h₁ h₂
  have inE : {a,a+d,a+2*d}∈E := by
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨?_,?_⟩,a,d,hd,rfl⟩
    · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ha (And.intro hb hz)
    · rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
  apply hc _ inE
  refine ⟨c a,?_⟩
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · rfl
  · exact h₁.symm
  · exact (h₁.trans h₂).symm

private theorem palette_union (T : Finset ℕ) (V W L : Finset ℕ) (m n p : ℕ)
    (part : ∀ x∈T, x∈V ∨ x∈W ∨ x∈L)
    (f g h : ℕ→ℕ)
    (fb : ∀ x∈V, f x < m) (gb : ∀ x∈W,g x < n) (hb : ∀ x∈L,h x < p)
    (fp : ∀ a d : ℕ, 0 < d → a∈V → a+d∈V → a+2*d∈V → f a=f (a+d) → f (a+d)=f (a+2*d) → False)
    (gp : ∀ a d : ℕ, 0 < d → a∈W → a+d∈W → a+2*d∈W → g a=g (a+d) → g (a+d)=g (a+2*d) → False)
    (hp : ∀ a d : ℕ, 0 < d → a∈L → a+d∈L → a+2*d∈L → h a=h (a+d) → h (a+d)=h (a+2*d) → False) :
    ∃ c : ℕ→ℕ, (∀ x∈T,c x < m+n+p) ∧
      ∀ a d : ℕ, 0 < d → a∈T → a+d∈T → a+2*d∈T → c a=c (a+d) → c (a+d)=c (a+2*d) → False := by
  let c (x : ℕ) := if x∈V then f x else if x∈W then m+g x else m+n+h x
  have classify (x : ℕ) (hx : x∈T) :
      (x∈V ∧ c x=f x ∧ c x < m) ∨
      (x∈W ∧ c x=m+g x ∧ m≤c x ∧ c x < m+n) ∨
      (x∈L ∧ c x=m+n+h x ∧ m+n≤c x ∧ c x < m+n+p) := by
    by_cases v : x∈V
    · exact Or.inl ⟨v,by simp [c,v],by simpa [c,v] using fb x v⟩
    by_cases w : x∈W
    · exact Or.inr (Or.inl ⟨w,by simp [c,v,w],by simp [c,v,w],by simpa [c,v,w] using gb x w⟩)
    have l : x∈L := ((part x hx).resolve_left v).resolve_left w
    exact Or.inr (Or.inr ⟨l,by simp [c,v,w],by simp [c,v,w],by simpa [c,v,w] using hb x l⟩)
  refine ⟨c,?_,?_⟩
  · intro x hx
    rcases classify x hx with ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ <;> omega
  · intro a d hd h₁ h₂ h₃ e₁ e₂
    rcases classify _ h₁ with ⟨av,af,ab⟩ | ⟨aw,ag,ab,ac⟩ | ⟨al,ah,ab,ac⟩ <;>
      rcases classify _ h₂ with ⟨bv,bf,bb⟩ | ⟨bw,bg,bb,bc⟩ | ⟨bl,bh,bb,bc⟩ <;>
      rcases classify _ h₃ with ⟨cv,cf,cb⟩ | ⟨cw,cg,cb,cc⟩ | ⟨cl,ch,cb,cc⟩
    all_goals first | omega | exact fp a d hd av bv cv (by omega) (by omega) |
      exact gp a d hd aw bw cw (by omega) (by omega) | exact hp a d hd al bl cl (by omega) (by omega)

private theorem ternary_residue (n : ℕ) :
    n % 3 ^ (padicValNat 3 n + 1) =
      (n / 3 ^ (padicValNat 3 n) % 3) * 3 ^ (padicValNat 3 n) := by
  let p := 3 ^ (padicValNat 3 n)
  change n % (p*3) = n/p%3*p
  have h : n/p*p=n := Nat.div_mul_cancel pow_padicValNat_dvd
  calc
    n % (p*3) = (n/p*p) % (3*p) := by rw [h, mul_comm 3 p]
    _ = _ := Nat.mul_mod_mul_right _ _ _

/-- On each shifted ternary residue cell, the same local palette can be reused. -/
private theorem glue_ternary (T : Finset ℕ) (b m : ℕ)
    (localPal : ∀ (level : ℕ) (c : Fin 2),
      let U := T.filter (fun x => (x+b+1) % 3^(level+1)=(c.val+1)*3^level)
      ∃ g : ℕ→ℕ, (∀ x∈U,g x < m) ∧
        ∀ a d : ℕ, 0 < d → a∈U → a+d∈U → a+2*d∈U → g a=g (a+d) → g (a+d)=g (a+2*d) → False) :
    ∃ B : Fin (2*m)→Finset ℕ, T⊆univ.biUnion B ∧ ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  choose g bound good using localPal
  let level (x : ℕ) := padicValNat 3 (x+b+1)
  let unit (x : ℕ) := (x+b+1)/3^(level x)%3
  have unitBounds (x : ℕ) : unit x=1 ∨ unit x=2 := ternary_unit_cases (n:=x+b+1) (by omega)
  let digit (x : ℕ) : Fin 2 := ⟨unit x-1,by have := unitBounds x; omega⟩
  have units (x : ℕ) : unit x=(digit x).val+1 := by
    change unit x=unit x-1+1
    have := unitBounds x
    omega
  let U (r : ℕ) (c : Fin 2) := T.filter (fun x => (x+b+1) % 3^(r+1)=(c.val+1)*3^r)
  have atCell (x : ℕ) (hx : x∈T) : x∈U (level x) (digit x) := by
    apply mem_filter.mpr
    refine ⟨hx,?_⟩
    rw [←units]
    exact ternary_residue _
  let idx : Fin 2 × Fin m ≃ Fin (2*m) := Fintype.equivFinOfCardEq (by simp)
  let B (i : Fin (2*m)) := T.filter fun x => digit x=(idx.symm i).1 ∧ g (level x) (digit x) x=(idx.symm i).2.val
  refine ⟨B,?_,?_⟩
  · intro x hx
    have h : g (level x) (digit x) x < m := bound _ _ _ (atCell x hx)
    let i := idx (digit x,⟨_,h⟩)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,by simp [i]⟩⟩
  · intro i
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a,d,hd,mem⟩
    have a₁ : a ∈ B i := by simpa using mem 0 (by decide)
    have a₂ : a+d ∈ B i := by simpa using mem 1 (by decide)
    have a₃ : a+2*d ∈ B i := by simpa using mem 2 (by decide)
    obtain ⟨h₁,t₁,c₁⟩ := mem_filter.mp a₁
    obtain ⟨h₂,t₂,c₂⟩ := mem_filter.mp a₂
    obtain ⟨h₃,t₃,c₃⟩ := mem_filter.mp a₃
    have d₂ := t₂.trans t₁.symm
    have d₃ := t₃.trans t₁.symm
    have eq₁ : unit a=unit (a+d) := by rw [units a,units (a+d),d₂]
    have eq₂ : unit (a+d)=unit (a+2*d) := by rw [units (a+d),units (a+2*d),d₂,d₃]
    dsimp only [unit,level] at eq₁ eq₂
    obtain ⟨v₁,v₂⟩ := ternary_tag (a+b+1) d (by omega) hd
      (by simpa [add_assoc,add_left_comm,add_comm] using eq₁)
      (by simpa [add_assoc,add_left_comm,add_comm] using eq₂)
    have l₂ : level (a+d)=level a := by simpa [level,add_assoc,add_left_comm,add_comm] using v₁.symm
    have l₃ : level (a+2*d)=level a := by simpa [level,add_assoc,add_left_comm,add_comm] using (v₁.trans v₂).symm
    have a₂' := atCell (a+d) h₂
    have a₃' := atCell (a+2*d) h₃
    rw [l₂,d₂] at c₂ a₂'
    rw [l₃,d₃] at c₃ a₃'
    exact good (level a) (digit a) a d hd (atCell a h₁) a₂' a₃' (c₁.trans c₂.symm) (c₂.trans c₃.symm)

/-- Every finite set of at least two points has a translation on which each nonzero
ternary digit cell has at most half of the set. An m-coloring on each cell gives a
global 2m-coloring avoiding monochromatic three-term progressions. -/
theorem balanced_palette_transfer (T : Finset ℕ) (two : 2≤T.card) :
    ∃ b : ℕ, (∀ (r : ℕ) (c : Fin 2),
      2*(T.filter fun x => (x+b+1)%3^(r+1)=(c.val+1)*3^r).card≤T.card) ∧
    ∀ m : ℕ, (∀ (level : ℕ) (c : Fin 2),
      let U := T.filter (fun x => (x+b+1) % 3^(level+1)=(c.val+1)*3^level)
      ∃ g : ℕ→ℕ, (∀ x∈U,g x < m) ∧
        ∀ a d : ℕ, 0 < d → a∈U → a+d∈U → a+2*d∈U → g a=g (a+d) → g (a+d)=g (a+2*d) → False) →
      ∃ B : Fin (2*m)→Finset ℕ, T⊆univ.biUnion B ∧ ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3 := by
  obtain ⟨b,bal⟩ := balanced_ternary_annuli T two
  exact ⟨b,fun r c => bal r (c.val+1) (by omega), glue_ternary T b⟩
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  rintro ⟨K₁,hM⟩ ⟨K₂,hP⟩
  refine ⟨2*(K₁+K₂+3),?_⟩
  filter_upwards [hM,hP] with N midbound endbound
  intro S inside free dense count
  let k := (N/S.card).sqrt+1
  have hk : 0 < k := Nat.zero_lt_succ _
  dsimp only
  intro j many
  let T := S ∩ Ioc (2*2^j) (4*2^j)
  have ts : 2≤T.card := by
    let E := (T.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d})
    change k^3*(k+1) < 2*E.card at many
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < E.card by omega)
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    have h := card_le_card hs
    omega
  obtain ⟨b,balanced,cover⟩ := balanced_palette_transfer T ts
  have palettes : ∀ (level : ℕ) (c : Fin 2), let U := T.filter (fun x => (x+b+1) % 3^(level+1)=(c.val+1)*3^level)
      ∃ g : ℕ→ℕ, (∀ x∈U,g x < K₁*k+K₂*k+3*k) ∧
        ∀ a d : ℕ, 0 < d → a∈U → a+d∈U → a+2*d∈U → g a=g (a+d) → g (a+d)=g (a+2*d) → False := by
    intro r c
    let U := T.filter (fun x => (x+b+1) % 3^(r+1)=(c.val+1)*3^r)
    let E := (U.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d})
    let mid (x : ℕ) (e : Finset ℕ) := ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d} ∧ x=a+d
    let mids (x : ℕ) := E.filter (mid x)
    let ends (x : ℕ) := E.filter (fun e => x∈e ∧ ¬mid x e)
    let V := U.filter (fun x => k^2 < (mids x).card)
    let W := U.filter (fun x => (mids x).card≤k^2 ∧ k^2 < (ends x).card)
    let L := U.filter (fun x => (mids x).card≤k^2 ∧ (ends x).card≤k^2)
    obtain ⟨f,fb,fp⟩ := midbound S inside free dense count j many b r c (balanced r c)
    obtain ⟨g,gb,gp⟩ := endbound S inside free dense count j many b r c (balanced r c)
    have part : ∀ x∈U, x∈V ∨ x∈W ∨ x∈L := by
      intro x hx
      simp only [V,W,L,mem_filter,hx,true_and]
      omega
    have degree (x : ℕ) (hx:x∈L) :
        (((L.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d})).filter
          (fun e => x∈e)).card ≤ 2*k^2 := by
      have sub : (((L.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e={a,a+d,a+2*d})).filter
          (fun e => x∈e)) ⊆ mids x ∪ ends x := by
        intro e he
        obtain ⟨hep,hxe⟩ := mem_filter.mp he
        obtain ⟨hel,progression⟩ := mem_filter.mp hep
        have eU : e∈E := mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨(mem_powersetCard.mp hel).1.trans (filter_subset ..),(mem_powersetCard.mp hel).2⟩,progression⟩
        by_cases hm : mid x e
        · exact mem_union_left _ (mem_filter.mpr ⟨eU,hm⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨eU,hxe,hm⟩)
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
      have bound := (card_le_card sub).trans (card_union_le (mids x) (ends x))
      omega
    obtain ⟨c,cp⟩ := sparse_ap_palette L k hk degree
    exact palette_union U V W L (K₁*k) (K₂*k) (3*k) part f g (fun x => (c x).val)
      fb gb (fun x _ => (c x).isLt) fp gp (fun a d hd h₁ h₂ h₃ e₁ e₂ =>
        cp a d hd h₁ h₂ h₃ (Fin.ext e₁) (Fin.ext e₂))
  obtain ⟨B,cov,pure⟩ := cover _ palettes
  have small : 2*(K₁*k+K₂*k+3*k) ≤ (2*(K₁+K₂+3)+2)*k := by nlinarith [show 0 ≤ k by omega]
  exact OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1.pad small
    (by positivity) B cov pure

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1_H2_R1
