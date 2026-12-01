/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import LayerWalk
import LayerContradiction
import LayerInduction
import ThreeLayer

namespace CyclicLayers

private abbrev mass (L : List Layer) : ℤ := (L.map Prod.snd).sum
private abbrev occ (L : List Layer) : ℤ := (L.map Prod.fst).sum
private abbrev Good (c : Layer) : Prop := 0 ≤ c.2 ∧ 2*c.1 ≤ c.2*(c.2-1)
private abbrev Bound (L : List Layer) : Prop := 6*occ L ≤ PlanarLayers.energy (mass L)

private theorem mass_nonneg {L : List Layer} (h : ∀ c∈L,0 ≤ c.2) : 0 ≤ mass L := by
  induction L with
  | nil => simp [mass]
  | cons x xs ih =>
    have := ih (fun c hc => h c (by simp [hc]))
    simpa only [mass, List.map_cons, List.sum_cons] using add_nonneg (h x (by simp)) this

private theorem cost_le_mass {L : List Layer} (h : ∀ c∈L,0 ≤ c.2) {x : Layer} (hx : x∈L) :
    x.2 ≤ mass L := by
  obtain ⟨U,V,rfl,_⟩ := List.eq_append_cons_of_mem hx
  have hu := mass_nonneg (L := U) (fun c hc => h c (by simp [hc]))
  have hv := mass_nonneg (L := V) (fun c hc => h c (by simp [hc]))
  simp only [mass, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at *
  omega

/-- A split records the predecessor of a nondecreasing step costing at most half the total. -/
private def Cheap (p M : ℤ) (L : List Layer) : Prop :=
  ∃ (U : List Layer) (c : Layer) (V : List Layer) (b : ℤ),
    L=U++c::V ∧ Walk p U b ∧ b ≤ c.1 ∧ 2*c.2 ≤ M

private theorem cheap_or_descending {p z M : ℤ} {L : List Layer} (walk : Walk p L z)
    (light : ∀ c∈L,2*c.2 ≤ M) :
    Cheap p M L ∨ ((L ≠ [] → z<p) ∧ ∀ c∈L,1 ≤ c.2) := by
  induction L generalizing p with
  | nil => exact Or.inr ⟨by simp,by simp⟩
  | cons c L ih =>
    obtain ⟨edge,tail⟩ := walk
    by_cases rise : p ≤ c.1
    · exact Or.inl ⟨[],c,L,p,rfl,rfl,rise,light c (by simp)⟩
    rcases ih tail (fun d h => light d (by simp [h])) with good|⟨fall,positive⟩
    · obtain ⟨U,d,V,b,split,wu,step,wcost⟩ := good
      exact Or.inl ⟨c::U,d,V,b,by simp [split],⟨edge,wu⟩,step,wcost⟩
    · right
      constructor
      · intro _
        by_cases empty : L=[]
        · subst L
          change c.1=z at tail
          omega
        · exact lt_trans (fall empty) (by omega)
      · intro d hd
        rcases List.mem_cons.mp hd with rfl|hd
        · omega
        · exact positive d hd

private theorem cheap_delete {z : ℤ} {L : List Layer} (len : 4 ≤ L.length)
    (walk : Walk z L z) (good : ∀ c∈L,Good c) (del : Cheap z (mass L) L)
    (ih : ∀ (K : List Layer) (b : ℤ), K.length<L.length → 3 ≤ K.length →
      Walk b K b → (∀ c∈K,Good c) → Bound K) : Bound L := by
  obtain ⟨U,c,V,b,rfl,wu,rise,light⟩ := del
  obtain ⟨b',wu',edge,wend⟩ := (walk_append_iff U (c::V)).mp walk
  have b_eq : b=b' := walk_end_unique wu wu'
  subst b'
  let K := V++U
  have kwalk : Walk c.1 K b := (walk_append_iff V U).mpr ⟨z,wend,wu⟩
  have klen : K.length+1=(U++c::V).length := by simp [K]; omega
  have kne : K ≠ [] := by intro e; rw [e, List.length_nil] at klen; omega
  have weak := walk_lower_start kwalk kne rise
  have kb := ih K b (by omega) (by omega) weak (fun d hd => by
    apply good d
    simp only [K,List.mem_append,List.mem_cons] at hd ⊢
    tauto)
  have cg := good c List.mem_append_cons_self
  have drop := PlanarLayers.delete_bound (mass (U++c::V)) c.2 c.1 cg.1 light cg.2
  have mass_eq : mass (U++c::V) - c.2 = mass K := by simp [K,mass]; ring
  rw [mass_eq] at drop
  have occ_eq : occ (U++c::V) = c.1 + occ K := by simp [K,occ];ring
  change 6*occ (U++c::V) ≤ _
  rw [occ_eq]
  unfold Bound at kb
  omega

private theorem three_base {z : ℤ} {L : List Layer} (len : L.length=3)
    (walk : Walk z L z) (good : ∀ c∈L,Good c) : Bound L := by
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, L=[a,b,c] := by
    match L with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  obtain ⟨hza,hab,hbc,hcz⟩ := walk
  change c.1=z at hcz
  subst z
  obtain ⟨ga0,ga⟩ := good a (by simp)
  obtain ⟨gb0,gb⟩ := good b (by simp)
  obtain ⟨gc0,gc⟩ := good c (by simp)
  simpa [Bound,occ,mass,PlanarLayers.energy,add_assoc] using
    ThreeLayer.cyclic a.2 b.2 c.2 a.1 b.1 c.1 ga0 gb0 gc0 ga gb gc hza hab hbc

private theorem length_le_mass {L : List Layer} (positive : ∀c∈L,1 ≤ c.2) :
    (L.length : ℤ) ≤ mass L := by
  induction L with
  | nil => simp [mass]
  | cons c ls ih =>
    have h := positive c (by simp)
    have t := ih (fun x hx => positive x (by simp [hx]))
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    omega

private theorem focus_heavy {c : Layer} {T : List Layer} {z : ℤ} (len : 3 ≤ T.length)
    (edge : z ≤ c.1+c.2) (walk : Walk c.1 T z) (good : ∀ x∈c::T,Good x)
    (heavy : mass (c::T)<2*c.2)
    (ih : ∀ (K : List Layer) (b : ℤ), K.length<(c::T).length → 3 ≤ K.length →
      Walk b K b → (∀ x∈K,Good x) → Bound K) : Bound (c::T) := by
  have gc := good c (by simp)
  have gt : ∀ x∈T,Good x := fun x hx => good x (by simp [hx])
  have mc : mass (c::T)=c.2+mass T := by simp [mass]
  have light (x) (hx : x∈T) : 2*x.2 ≤ mass (c::T) := by
    have le := cost_le_mass (fun y hy => (gt y hy).1) hx
    omega
  rcases cheap_or_descending walk light with ch|⟨desc,positive⟩
  · obtain ⟨U,x,V,b,split,wu,rise,cost⟩ := ch
    apply cheap_delete (z := z) (L := c::T) (by simp; omega) ⟨edge,walk⟩ good _ ih
    exact ⟨c::U,x,V,b,by simp [split],⟨edge,wu⟩,rise,cost⟩
  have ne : T ≠ [] := by intro e; subst T; simp at len
  have rise := (desc ne).le
  have wk := walk_lower_start walk ne rise
  have smaller := ih T z (by simp) len wk gt
  have cost3 : 3 ≤ mass T := by
    have l3 : (3:ℤ) ≤ (T.length:ℤ) := by exact_mod_cast len
    exact l3.trans (length_le_mass positive)
  by_cases fit : 2*c.1 ≤ mass T*(mass T-1)
  · have pay := PlanarLayers.delete_bound (2*mass T) (mass T) c.1 (by omega) (by omega) fit
    rw [show 2*mass T-mass T=mass T by ring] at pay
    have monotone : PlanarLayers.energy (2*mass T) ≤ PlanarLayers.energy (mass (c::T)) := by
      unfold PlanarLayers.energy
      have p1 : 0 ≤ mass (c::T) - 2*mass T := by omega
      have p2 : 0 ≤ mass (c::T) + 2*mass T - 3 := by omega
      nlinarith [mul_nonneg p1 p2]
    have count : occ (c::T)=c.1+occ T := by simp [occ]
    change 6*occ (c::T) ≤ _
    rw [count]
    unfold Bound at smaller
    omega
  · exfalso
    exact PlanarLayers.large_peak_impossible c.1 (mass T) T len rfl positive (fun x hx => (gt x hx).2)
      (walk_drop_bound walk (fun x hx => (gt x hx).1)) (by omega)

/-- Any cyclic list of at least three integer occupancies with nonnegative step
costs, triangular bounds at each layer, and the predecessor difference bound. -/
theorem cyclic_occupancy_bound (L : List Layer) (start : ℤ) (hlen : 3 ≤ L.length)
    (walk : Walk start L start)
    (good : ∀ c∈L, 0 ≤ c.2 ∧ 2*c.1 ≤ c.2*(c.2-1)) :
    6*(L.map Prod.fst).sum ≤ ((L.map Prod.snd).sum)^2 - 3*(L.map Prod.snd).sum + 6 := by
  change Bound L
  induction len_eq : L.length using Nat.strong_induction_on generalizing L start with
  | h n ih =>
    have small (K : List Layer) (b : ℤ) (len : K.length<L.length) (minlen : 3 ≤ K.length)
        (w : Walk b K b) (g : ∀ c∈K,Good c) : Bound K :=
      ih K.length (by omega) K b minlen w g rfl
    by_cases base : L.length=3
    · exact three_base base walk good
    have four : 4 ≤ L.length := by omega
    by_cases has : ∃ c∈L, mass L<2*c.2
    · obtain ⟨c,hc,heavy⟩ := has
      obtain ⟨U,V,split,_⟩ := List.eq_append_cons_of_mem hc
      subst L
      let T := V++U
      have len : (c::T).length=(U++c::V).length := by simp [T]; omega
      have count : occ (c::T)=occ (U++c::V) := by simp [occ,T];ring
      have cost : mass (c::T)=mass (U++c::V) := by simp [mass,T];ring
      obtain ⟨z,wu,edge,wv⟩ := (walk_append_iff U (c::V)).mp walk
      have wt : Walk c.1 T z := (walk_append_iff V U).mpr ⟨start,wv,wu⟩
      have gt : ∀ d∈c::T,Good d := by
        intro d hd
        apply good d
        simp only [T,List.mem_append,List.mem_cons] at hd ⊢
        tauto
      have completed := focus_heavy (c := c) (by simp only [List.length_cons] at len; omega) edge wt gt
        (by rwa [cost]) (fun K b len' hK w g => small K b (by omega) hK w g)
      unfold Bound at completed ⊢
      rwa [count,cost] at completed
    · have light : ∀ c∈L,2*c.2 ≤ mass L := by
        intro c hc
        exact le_of_not_gt (fun h => has ⟨c,hc,h⟩)
      rcases cheap_or_descending walk light with ch|⟨fall,_⟩
      · exact cheap_delete four walk good ch small
      · have nonempty : L ≠ [] := by intro e; subst L; simp at four
        exact (lt_irrefl _ (fall nonempty)).elim

#print axioms cyclic_occupancy_bound
end CyclicLayers
