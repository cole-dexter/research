/-
The main theorem: a planar Newtonian central configuration of positive masses on the unit circle,
with the centre of the circle as centre of the central-configuration equations, is the regular
`n`-gon with equal masses.

The theorem and its proof are due to the preprint hexagon:2610.00526 ("Rigidity of Newtonian
Centered Co-Circular Central Configurations", 24 Oct 2026).  This file is the last step of an
independent formalisation.
-/
import Chenciner.Final.Derived
import Chenciner.Equality.Assembly
import Chenciner.Geometry.Converse

namespace Chenciner

/-- **Main theorem.**  See `Chenciner/Statement.lean` for `MainTheorem`, `IsCCC`,
`IsRegularEqual`. -/
theorem mainTheorem : MainTheorem :=
  EqCase.mainTheorem_of_expSum_eq fun _ c _ _ hs => Final.expSum_eq c hs

/-- The converse: equal positive masses at the vertices of a regular `n`-gon are a centred
co-circular central configuration. -/
theorem converse_holds : Converse :=
  Geom.converse

/-- The dimensional statement of the preprint (Theorem 1 there). -/
theorem paperTheorem : PaperTheorem :=
  Geom.paperTheorem_of_main mainTheorem

end Chenciner
