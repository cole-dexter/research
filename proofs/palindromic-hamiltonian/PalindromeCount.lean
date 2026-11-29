import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/
namespace PalindromeHamiltonian

variable {G : Type*} [Group G] [DecidableEq G]

/-- Walk vertices, including the initial vertex, in chronological order. -/
def vertices (x : G) : List G → List G
  | [] => [x]
  | g::w => x::vertices (x*g) w

/-- The steps are palindromic, their terminal vertex is y, and the walk visits
precisely S with no repetition. -/
def Valid (S : Finset G) (x y : G) (w : List G) : Prop :=
  w.reverse=w ∧ x*w.prod=y ∧ (vertices x w).Nodup ∧ (vertices x w).toFinset=S

omit [DecidableEq G] in
private theorem vertices_snoc (x : G) (w : List G) (g : G) :
    vertices x (w++[g])=vertices x w ++ [(x*w.prod)*g] := by
  induction w generalizing x with
  | nil => simp [vertices]
  | cons a w ih => simp [vertices,ih,mul_assoc]

omit [Group G] in
private theorem endpoint_list (S : Finset G) (x y : G) (l : List G) :
    (x::(l++[y])).Nodup ∧ (x::(l++[y])).toFinset=S ↔
      (x∈S ∧ y∈S ∧ x≠y) ∧ l.Nodup ∧ l.toFinset=(S.erase x).erase y := by
  have disjoint : (x::(l++[y])).Nodup ↔ x∉l ∧ x≠y ∧ l.Nodup ∧ y∉l := by
    simp only [List.nodup_cons,List.mem_append,List.mem_singleton,List.nodup_append]
    grind
  rw [disjoint]
  constructor
  · rintro ⟨⟨hx,xy,nodup,hy⟩,rfl⟩
    refine ⟨⟨by simp,by simp,xy⟩,nodup,?_⟩
    ext i
    simp only [Finset.mem_erase,List.mem_toFinset,List.mem_cons,List.mem_append]
    grind
  · rintro ⟨⟨hx,hy,xy⟩,nodup,eq⟩
    have mem (i : G) : i∈l ↔ i≠y ∧ i≠x ∧ i∈S := by
      rw [←List.mem_toFinset,eq]
      simp
    refine ⟨⟨by simp [mem],xy,nodup,by simp [mem]⟩,?_⟩
    ext i
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,mem]
    grind

theorem valid_wrap (S : Finset G) (x y g : G) (w : List G) :
    Valid S x y (g::(w++[g])) ↔
      (x∈S ∧ y∈S ∧ x≠y) ∧ Valid ((S.erase x).erase y) (x*g) (y*g⁻¹) w := by
  have pal : (g::(w++[g])).reverse=g::(w++[g]) ↔ w.reverse=w := by simp
  have endp : x*(g::(w++[g])).prod=y ↔ (x*g)*w.prod=y*g⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    simp [mul_assoc]
  unfold Valid
  rw [pal,endp]
  constructor
  · rintro ⟨hp,endEq,nd,setEq⟩
    have last : ((x*g)*w.prod)*g=y := by simp [endEq]
    simp only [vertices,vertices_snoc,last] at nd setEq
    obtain ⟨bound,ok,correct⟩ := (endpoint_list S x y _).mp ⟨nd,setEq⟩
    exact ⟨bound,hp,endEq,ok,correct⟩
  · rintro ⟨valid,hp,endEq,nd,setEq⟩
    have last : ((x*g)*w.prod)*g=y := by simp [endEq]
    simp only [vertices,vertices_snoc,last]
    exact ⟨hp,endEq,(endpoint_list S x y _).mpr ⟨valid,nd,setEq⟩⟩

private theorem base_iff (S : Finset G) (x y : G) (w : List G) :
    w.length=1 ∧ Valid S x y w ↔ (x≠y ∧ S={x,y}) ∧ w=[x⁻¹*y] := by
  constructor
  · rintro ⟨len,h⟩
    obtain ⟨g,rfl⟩ := List.length_eq_one_iff.mp len
    have eq : x*g=y := by simpa using h.2.1
    have neq : x≠y := by simpa [vertices,eq] using h.2.2.1
    have setEq : {x,y}=S := by simpa [vertices,eq] using h.2.2.2
    exact ⟨⟨neq,setEq.symm⟩,by simp [←eq]⟩
  · rintro ⟨⟨ne,rfl⟩,rfl⟩
    simp [Valid,vertices,ne]

omit [Group G] [DecidableEq G] in
private theorem peel {w : List G} {n : ℕ} (len : w.length=n+2) (pal : w.reverse=w) :
    ∃ g u, w=g::(u++[g]) ∧ u.length=n := by
  cases w with
  | nil => simp at len
  | cons g rest =>
    induction rest using List.reverseRecOn with
    | nil => simp at len
    | append_singleton rest z =>
      have same : z=g := by simpa using congrArg List.head? pal
      subst z
      refine ⟨g,rest,rfl,?_⟩
      simp at len
      omega

variable [Fintype G]

/-- Enumerate odd-length palindromic walks outside-in. At a step, the two
endpoints are removed before recursing on the remaining target vertices. -/
def words : ℕ → Finset G → G → G → Finset (List G)
  | 0, S, x, y =>
    if x≠y ∧ S={x,y} then {[x⁻¹*y]} else ∅
  | k+1, S, x, y =>
    if x∈S ∧ y∈S ∧ x≠y then
      Finset.univ.biUnion fun g =>
        (words k ((S.erase x).erase y) (x*g) (y*g⁻¹)).image (fun u => g::(u++[g]))
    else ∅

theorem mem_words (k : ℕ) (S : Finset G) (x y : G) (w : List G) :
    w∈words k S x y ↔ w.length=2*k+1 ∧ Valid S x y w := by
  induction k generalizing S x y w with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,base_iff]
    by_cases h : x≠y ∧ S={x,y} <;> simp [words,h]
  | succ k ih =>
    constructor
    · intro hw
      by_cases valid : x∈S ∧ y∈S ∧ x≠y
      · simp only [words,if_pos valid,Finset.mem_biUnion,Finset.mem_univ,true_and,
          Finset.mem_image] at hw
        obtain ⟨g,u,mem,rfl⟩ := hw
        obtain ⟨len,hu⟩ := (ih _ _ _ _).mp mem
        exact ⟨by simp;omega,(valid_wrap _ _ _ _ _).mpr ⟨valid,hu⟩⟩
      · simp [words,valid] at hw
    · rintro ⟨len,h⟩
      obtain ⟨g,u,rfl,lenU⟩ := peel (n:=2*k+1) (by omega : w.length=2*k+1+2) h.1
      obtain ⟨valid,inner⟩ := (valid_wrap _ _ _ _ _).mp h
      simp only [words,if_pos valid,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
      exact ⟨g,u,(ih _ _ _ _).mpr ⟨lenU,inner⟩,rfl⟩

/-- The scalar recurrence evaluated by the subset algorithm. -/
def count : ℕ → Finset G → G → G → ℕ
  | 0,S,x,y => if x≠y ∧ S={x,y} then 1 else 0
  | k+1,S,x,y =>
    if x∈S ∧ y∈S ∧ x≠y then
      ∑ g : G, count k ((S.erase x).erase y) (x*g) (y*g⁻¹)
    else 0

theorem count_eq_card (k : ℕ) (S : Finset G) (x y : G) :
    count k S x y = (words k S x y).card := by
  induction k generalizing S x y with
  | zero => by_cases h : x≠y ∧ S={x,y} <;> simp [words,count,h]
  | succ k ih =>
    by_cases valid : x∈S ∧ y∈S ∧ x≠y
    · rw [count,if_pos valid,words,if_pos valid,Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro g hg
        rw [ih,Finset.card_image_of_injective]
        intro u v eq
        exact List.append_cancel_right (List.cons.inj eq).2
      · rintro g _ h _ ne
        apply Finset.disjoint_left.mpr
        intro w wg wh
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp wg
        obtain ⟨v,_,eq⟩ := Finset.mem_image.mp wh
        exact ne (List.cons.inj eq).1.symm
    · simp [words,count,valid]

/-- All palindromic Hamiltonian words of length 2k+1, starting at the identity. -/
def hamiltonWords (k : ℕ) : Finset (List G) :=
  Finset.univ.biUnion fun y => words k Finset.univ 1 y

theorem mem_hamiltonWords (k : ℕ) (w : List G) :
    w∈hamiltonWords k ↔ w.length=2*k+1 ∧ w.reverse=w ∧
      (vertices 1 w).Nodup ∧ ∀ x : G, x ∈ vertices 1 w := by
  simp only [hamiltonWords,Finset.mem_biUnion,Finset.mem_univ,true_and,mem_words,Valid,one_mul]
  constructor
  · rintro ⟨y,len,pal,endp,nd,all⟩
    refine ⟨len,pal,nd,?_⟩
    intro x
    rw [←List.mem_toFinset,all]
    exact Finset.mem_univ _
  · rintro ⟨len,pal,nd,all⟩
    exact ⟨w.prod,len,pal,rfl,nd,Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (all x)⟩

theorem total_eq_card (k : ℕ) :
    ∑ y : G, count k Finset.univ 1 y = (hamiltonWords (G:=G) k).card := by
  rw [hamiltonWords,Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun y _ => count_eq_card k _ 1 y)
  · intro y _ z _ diff
    apply Finset.disjoint_left.mpr
    intro w a b
    have hy := ((mem_words k _ 1 y w).mp a).2.2.1
    have hz := ((mem_words k _ 1 z w).mp b).2.2.1
    exact diff (hy.symm.trans hz)

omit [DecidableEq G] [Fintype G] in
theorem vertex_is_prefix (x : G) (w : List G) (z : G) :
    z∈vertices x w → ∃ i : ℕ, x*(w.take i).prod=z := by
  induction w generalizing x with
  | nil =>
    simp only [vertices,List.mem_singleton]
    rintro rfl
    exact ⟨0,by simp⟩
  | cons a w ih =>
    intro h
    rcases List.mem_cons.mp h with rfl|inside
    · exact ⟨0,by simp⟩
    · obtain ⟨i,eq⟩ := ih (x*a) inside
      exact ⟨i+1,by simpa [mul_assoc] using eq⟩

end PalindromeHamiltonian
