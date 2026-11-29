import FlipCore

/-! Structure of the blue connected components at extremal red degree.
Co-authors and owners are Cole Dexter and GPT 6.2 Astra. -/

namespace FlipGraph

variable {V : Type*} {g : Coloring V}

theorem block_refl (g : Coloring V) (x : V) : BlueBlock g x x := Or.inl rfl

theorem block_symm {x y : V} (h : BlueBlock g x y) : BlueBlock g y x := by
  rcases h with rfl | direct | ⟨z,left,right⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (g.blue_symm direct))
  · exact Or.inr (Or.inr ⟨z,g.blue_symm right,g.blue_symm left⟩)

/-- Distinct vertices at blue distance at most two are adjacent in the full graph. -/
theorem block_adj (rigid : Rigid g) {x y : V} (h : BlueBlock g x y) (ne : x≠y) :
    g.adj x y := by
  rcases h with eq | blue | ⟨z,left,right⟩
  · exact False.elim (ne eq)
  · exact Or.inl blue
  · exact rigid.close_blue (g.blue_symm left) right ne

private theorem third_neighbor [Fintype V] {b r : Nat} (game : IsFlip g b r)
    (hb : 3≤b) (a u c : V) : ∃ t, g.blue a t ∧ t≠u ∧ t≠c := by
  classical
  by_contra! none
  have cover : neighbors g.blue a ⊆ ({u,c} : Finset V) := by
    intro t ht
    have blue : g.blue a t := by simpa [neighbors] using ht
    by_cases h : t=u
    · simp [h]
    · simp [none t blue h]
  have count := (Finset.card_le_card cover).trans Finset.card_le_two
  rw [game.blue_degree a] at count
  omega

/-- Every three-edge blue walk admits a zero-, one-, or two-edge shortcut. -/
private theorem shorten_three [Fintype V] {b r : Nat} (game : IsFlip g b r) (hb : 3≤b)
    (rigid : Rigid g) {u a c v : V} (ua : g.blue u a) (ac : g.blue a c)
    (cv : g.blue c v) : BlueBlock g u v := by
  classical
  by_cases eq : u=c
  · subst c; exact Or.inr (Or.inl cv)
  by_cases eq' : a=v
  · subst v; exact Or.inr (Or.inl ua)
  by_cases uc : g.blue u c
  · exact Or.inr (Or.inr ⟨c,uc,cv⟩)
  by_cases av : g.blue a v
  · exact Or.inr (Or.inr ⟨a,ua,av⟩)
  have ruc : g.red u c := (rigid.close_blue (g.blue_symm ua) ac eq).resolve_left uc
  have rav : g.red a v := (rigid.close_blue (g.blue_symm ac) cv eq').resolve_left av
  obtain ⟨t,atBlue,tu,tc⟩ := third_neighbor game hb a u c
  have utAdj := rigid.close_blue (g.blue_symm ua) atBlue tu.symm
  have tcAdj := rigid.close_blue atBlue ac tc
  have ut : g.blue u t := utAdj.resolve_right fun rut =>
    rigid.red_independent rut ruc tcAdj
  have tcBlue : g.blue t c := tcAdj.resolve_right fun rtc =>
    rigid.red_independent (g.red_symm ruc) (g.red_symm rtc) utAdj
  by_cases tv : t=v
  · subst v; exact Or.inr (Or.inl ut)
  have tvAdj := rigid.close_blue (g.blue_symm tcBlue) cv tv
  have tvBlue := tvAdj.resolve_right fun rtv =>
    rigid.red_independent (g.red_symm rav) (g.red_symm rtv) (Or.inl atBlue)
  exact Or.inr (Or.inr ⟨t,ut,tvBlue⟩)

theorem block_step [Fintype V] {b r : Nat} (game : IsFlip g b r) (hb : 3≤b)
    (rigid : Rigid g) {x y z : V} (h : BlueBlock g x y) (edge : g.blue y z) :
    BlueBlock g x z := by
  rcases h with rfl | xy | ⟨t,xt,ty⟩
  · exact Or.inr (Or.inl edge)
  · exact Or.inr (Or.inr ⟨y,xy,edge⟩)
  · exact shorten_three game hb rigid xt ty edge

theorem block_trans [Fintype V] {b r : Nat} (game : IsFlip g b r) (hb : 3≤b)
    (rigid : Rigid g) {x y z : V} (h : BlueBlock g x y) (j : BlueBlock g y z) :
    BlueBlock g x z := by
  rcases j with rfl | yz | ⟨t,yt,tz⟩
  · exact h
  · exact block_step game hb rigid h yz
  · exact block_step game hb rigid (block_step game hb rigid h yt) tz

theorem block_equivalence [Fintype V] {b r : Nat} (game : IsFlip g b r) (hb : 3≤b)
    (rigid : Rigid g) : Equivalence (BlueBlock g) :=
  ⟨block_refl g, block_symm, block_trans game hb rigid⟩

/-- The equivalence classes are exactly the blue connected components. -/
theorem block_iff_reachable [Fintype V] {b r : Nat} (game : IsFlip g b r) (hb : 3≤b)
    (rigid : Rigid g) {x y : V} :
    BlueBlock g x y ↔ Relation.ReflTransGen g.blue x y := by
  constructor
  · rintro (rfl | direct | ⟨t,xt,ty⟩)
    · exact .refl
    · exact .single direct
    · exact (Relation.ReflTransGen.single xt).tail ty
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ step ih => exact block_step game hb rigid ih step

/-- In a blue component the full graph is complete, and no vertex has two red
neighbors in that component. This applies to a center outside the component as well. -/
theorem red_in_block_unique (rigid : Rigid g) {v x y : V}
    (rx : g.red v x) (ry : g.red v y) (same : BlueBlock g x y) : x=y := by
  by_contra ne
  exact rigid.red_independent rx ry (block_adj rigid same ne)

/-- All centers in a blue component have the same block of vertices. -/
theorem block_vertices_eq [Fintype V] {b r : Nat} (game : IsFlip g b r) (hb : 3≤b)
    (rigid : Rigid g) {x y : V} (same : BlueBlock g x y) :
    neighbors (BlueBlock g) x = neighbors (BlueBlock g) y := by
  ext z
  simp only [mem_neighbors]
  exact ⟨block_trans game hb rigid (block_symm same),block_trans game hb rigid same⟩

/-- In a blue component, the vertices consist of the center, its blue neighbors
and at most one further vertex joined to it by a red edge. -/
theorem block_card_decomposition [Fintype V] [DecidableEq V] {b r : Nat}
    (game : IsFlip g b r) (hb : 3≤b) (rigid : Rigid g) (x : V) :
    (neighbors (BlueBlock g) x).card =
      b+1+((neighbors (BlueBlock g) x) ∩ (neighbors g.red x)).card ∧
    ((neighbors (BlueBlock g) x) ∩ (neighbors g.red x)).card ≤ 1 := by
  classical
  let bx := neighbors g.blue x
  let rx := (neighbors (BlueBlock g) x) ∩ (neighbors g.red x)
  have partition : neighbors (BlueBlock g) x = insert x (bx ∪ rx) := by
    ext y
    simp only [bx,rx,mem_neighbors,Finset.mem_insert,Finset.mem_union,Finset.mem_inter]
    constructor
    · intro h
      by_cases eq : x=y
      · exact Or.inl eq.symm
      · rcases block_adj rigid h eq with blue | red
        · exact Or.inr (Or.inl blue)
        · exact Or.inr (Or.inr ⟨h,red⟩)
    · rintro (rfl | blue | ⟨h,_⟩)
      · exact block_refl g _
      · exact Or.inr (Or.inl blue)
      · exact h
  have dj : Disjoint bx rx := by
    apply Finset.disjoint_left.mpr
    simp only [bx,rx,mem_neighbors,Finset.mem_inter]
    exact fun _ blue rr => g.disjoint blue rr.2
  have absent : x ∉ bx ∪ rx := by
    simp [bx,rx,g.blue_irrefl,g.red_irrefl]
  have f := congrArg Finset.card partition
  rw [Finset.card_insert_of_notMem absent,Finset.card_union_of_disjoint dj,
    show bx.card=b from game.blue_degree x] at f
  constructor
  · change _ = b+1+rx.card
    omega
  · refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨xu,ru⟩ := Finset.mem_inter.mp hu
    obtain ⟨xv,rv⟩ := Finset.mem_inter.mp hv
    apply red_in_block_unique rigid (mem_neighbors.mp ru) (mem_neighbors.mp rv)
    exact block_trans game hb rigid (block_symm (mem_neighbors.mp xu)) (mem_neighbors.mp xv)

/-- A blue component is a complete blue graph on b+1 vertices, or the complete
graph on b+2 vertices with a perfect matching of red edges deleted from the
blue graph. The two cases specify the entire internal red graph. -/
theorem blue_component_classification [Fintype V] {b r : Nat}
    (game : IsFlip g b r) (hb : 3≤b) (rigid : Rigid g) (x : V) :
    ((neighbors (BlueBlock g) x).card = b+1 ∧
      ∀ u v, BlueBlock g x u → BlueBlock g x v → u≠v → g.blue u v) ∨
    ((neighbors (BlueBlock g) x).card = b+2 ∧
      ∀ u, BlueBlock g x u → ∃! v, BlueBlock g x v ∧ g.red u v) := by
  classical
  let s := neighbors (BlueBlock g) x
  obtain ⟨count,small⟩ := block_card_decomposition game hb rigid x
  by_cases full : s.card=b+1
  · refine Or.inl ⟨full,?_⟩
    intro u v hu hv ne
    have uv := block_trans game hb rigid (block_symm hu) hv
    apply (block_adj rigid uv ne).resolve_right
    intro red
    have ⟨card,_⟩ := block_card_decomposition game hb rigid u
    have eq := block_vertices_eq game hb rigid hu
    have bu : (neighbors (BlueBlock g) u).card = b+1 := eq ▸ full
    have pos := Finset.card_pos.mpr (show ((neighbors (BlueBlock g) u) ∩
        (neighbors g.red u)).Nonempty from
      ⟨v,Finset.mem_inter.mpr ⟨mem_neighbors.mpr uv,mem_neighbors.mpr red⟩⟩)
    omega
  · have size : s.card=b+2 := by dsimp [s] at *; omega
    refine Or.inr ⟨size,?_⟩
    intro u hu
    have ⟨card,_⟩ := block_card_decomposition game hb rigid u
    have eq := block_vertices_eq game hb rigid hu
    have bu : (neighbors (BlueBlock g) u).card = b+2 := eq ▸ size
    have one : ((neighbors (BlueBlock g) u) ∩ (neighbors g.red u)).card=1 := by omega
    obtain ⟨v,mem,unique⟩ := Finset.card_eq_one_iff_existsUnique.mp one
    have prop := Finset.mem_inter.mp mem
    refine ⟨v,⟨block_trans game hb rigid hu (mem_neighbors.mp prop.1),mem_neighbors.mp prop.2⟩,?_⟩
    rintro v' ⟨hv',red⟩
    apply unique
    exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (block_trans game hb rigid (block_symm hu) hv'),
      mem_neighbors.mpr red⟩

end FlipGraph
