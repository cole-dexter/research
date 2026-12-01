# The centered qutrit Bell-line criterion in Lean

`WernerBell.bell_line_iff` treats a negative weight normalized to −1 at the identity Weyl operator and arbitrary positive weights on the four remaining pairs. Its right and left sides quantify over the four reciprocal-weight bounds and over all complex coefficient choices giving a singular three-by-three Weyl combination. The file proves both directions, the three-component complex Fourier identity and the normalization of the four Weyl expectations. It constructs the singular test matrices for necessity.

The written proof identifies matrix rank with Schmidt rank under vectorization, handles arbitrary signs and translations of the Bell weights, and derives the mixed-state, measurement, and decomposition results. [Paper and mathematical scope](../../papers/qutrit-bell-schmidt-number.md)

Use Lean 4.33.1 and a built Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`. Set `LEAN_PROJECT` to its path. From the repository root, run

```sh
source_file="$PWD/proofs/qutrit-bell-schmidt-number/BellLineBound.lean"
(cd "$LEAN_PROJECT" && lake env lean -j1 -DwarningAsError=true "$source_file")
```

The five `#print axioms` commands each report `propext`, `Classical.choice`, and `Quot.sound`. [Lean source](BellLineBound.lean)
