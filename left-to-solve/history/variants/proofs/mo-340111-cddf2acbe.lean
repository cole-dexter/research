import OMAStatements.S_mo_340111

namespace P340111

open CategoryTheory

abbrev C := Discrete Bool

theorem no_hom : IsEmpty ((⟨true⟩ : C) ⟶ ⟨false⟩) :=
  ⟨fun f => Bool.noConfusion (Discrete.eq_of_hom f)⟩

theorem not_sheaf : ¬ Presieve.IsSheaf (⊤ : GrothendieckTopology C) (yoneda.obj (⟨false⟩ : C)) := by
  intro h
  have hS := h (⊥ : Sieve (⟨true⟩ : C)) (by simp)
  let x : Presieve.FamilyOfElements (yoneda.obj (⟨false⟩ : C)) (⊥ : Sieve (⟨true⟩ : C)).arrows :=
    fun _ _ hf => False.elim hf
  obtain ⟨t, -, -⟩ := hS x (by intro _ _ _ _ _ _ _ h₁; exact h₁.elim)
  exact no_hom.false t

theorem not_stack : ¬ (OMA.S_mo_340111.fibresOfOver (⟨false⟩ : C)).IsStack (⊤ : GrothendieckTopology C) := by
  intro h
  have hR : (⊥ : Sieve (⟨true⟩ : C)) ∈ (⊤ : GrothendieckTopology C) ⟨true⟩ := by simp
  have hE := Pseudofunctor.IsStack.essSurj_of_sieve (OMA.S_mo_340111.fibresOfOver (⟨false⟩ : C)) _ hR
  have hι : IsEmpty ((⊥ : Sieve (⟨true⟩ : C)).arrows.category) :=
    ⟨fun i => i.2⟩
  let D : (OMA.S_mo_340111.fibresOfOver (⟨false⟩ : C)).DescentData
      (fun (f : (⊥ : Sieve (⟨true⟩ : C)).arrows.category) => f.obj.hom) :=
    { obj := fun i => isEmptyElim i
      hom := by intro _ _ i; exact isEmptyElim i
      pullHom_hom := by intro _ _ _ _ _ _ i; exact isEmptyElim i
      hom_self := by intro _ _ i; exact isEmptyElim i
      hom_comp := by intro _ _ i; exact isEmptyElim i }
  let o := Functor.objPreimage ((OMA.S_mo_340111.fibresOfOver (⟨false⟩ : C)).toDescentData
    (fun (f : (⊥ : Sieve (⟨true⟩ : C)).arrows.category) => f.obj.hom)) D
  exact no_hom.false o.as

end P340111

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340111.main) := by
  rintro (h | h)
  · exact P340111.not_sheaf (h _ _ _)
  · exact P340111.not_stack (h _ _ _)
