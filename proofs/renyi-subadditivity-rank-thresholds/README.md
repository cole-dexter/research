# Lean checks for the Rényi rank thresholds

Use Lean 4.33.1 with a built Mathlib checkout at revision `0df444a360eaa60ab8c11dca51a86af692955474`. From this source directory, set `LEAN_PROJECT` to the path of that checkout and run the commands below. The commands use temporary object files and the Lean binary selected by the project.

```sh
objects="$(mktemp -d)"
lean_bin="$(cd "$LEAN_PROJECT" && lake env which lean)"
mathlib_path="$(cd "$LEAN_PROJECT" && lake env python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath, os.environ["LEAN_PATH"].split(os.pathsep))))')"
export LEAN_PATH="$objects:$mathlib_path"
"$lean_bin" -j1 -DwarningAsError=true -o "$objects/RenyiLShape.olean" RenyiLShape.lean
"$lean_bin" -j1 -DwarningAsError=true -o "$objects/ThreeAtomTable.olean" ThreeAtomTable.lean
"$lean_bin" -j1 -DwarningAsError=true BornMixture.lean
"$lean_bin" -j1 -DwarningAsError=true AcuteL.lean
```

The first module proves the L-shaped inequality, strictness for two positive off-corner entries, and equality exactly when an off-corner entry vanishes. The second checks all placements of three nonnegative masses on distinct cells, allowing arbitrary row and column labels. The modules print axioms for all four public inequalities and equivalences. Each uses `propext`, `Classical.choice` and `Quot.sound`. The manuscript supplies the quantum argument from the classical result.

`BornMixture.lean` proves that squared overlaps in a unitary change of basis form a doubly stochastic matrix. It uses the Birkhoff–von Neumann theorem to transfer a common lower bound on permutation placements to the new basis for a concave objective. The entropy concavity argument is in the paper. `AcuteL.lean` gives a separate radical proof for an L-shaped table at order one half and verifies the strict inequality for the four-level counterexample of Zuppardo and coauthors. Both files print their axiom dependencies.
