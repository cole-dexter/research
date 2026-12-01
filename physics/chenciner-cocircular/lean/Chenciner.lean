/-
Root of the library.  Everything reachable from this file is free of `sorry`.

Final results: `Chenciner.mainTheorem : MainTheorem`, `Chenciner.converse_holds : Converse`,
`Chenciner.paperTheorem : PaperTheorem` (in `Chenciner/Main.lean`); statements in
`Chenciner/Statement.lean`; axiom check and sanity lemmas in `Chenciner/Audit.lean`.
-/
import Chenciner.Statement
import Chenciner.Reduction
import Chenciner.Quadrature.Triangle
import Chenciner.Quadrature.Lemma1
import Chenciner.Scalar
import Chenciner.Defs
import Chenciner.Quadrature.Corollaries
import Chenciner.Lift
import Chenciner.Period.Check
import Chenciner.Kernels.Statements
import Chenciner.Geometry.Check
import Chenciner.Equality.Check
import Chenciner.Equality.Assembly
import Chenciner.Balance.Check
import Chenciner.Mixed.Check
import Chenciner.Equality.CheckEq
import Chenciner.Final.Derived
import Chenciner.Main
import Chenciner.Audit
