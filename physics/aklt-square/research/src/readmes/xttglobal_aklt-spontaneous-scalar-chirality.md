# Time-reversal breaking in rotation-invariant AKLT ground states

Paper: *Time-reversal breaking in rotation-invariant AKLT ground states* ([doi:10.5281/zenodo.24700072](https://doi.org/10.5281/zenodo.24700072)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 proofs of Theorems 1 and 2 and of the finite-graph cutwidth bound (16): for the isotropic AKLT models in dimensions 2 and 3 with m t large there are two rotation-invariant frustration-free states of opposite staggered scalar chirality exchanged by time reversal, the torus ground singlet has long-range chirality correlations, and the least positive energies overall, among singlets and among singlets of momentum (π,…,π) lie between two exponentials in the surface area; in dimension 2 every frustration-free state is rotation invariant, with power-law decay of spin correlations and vanishing Néel second moment.

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`Axioms.lean` is not part of the default target; it prints the axioms used by each theorem in the table below. To replay the proofs in the Lean kernel after the build, run `LEAN_NUM_THREADS=1 lake env leanchecker -v AKLT Foundations Chiral`. `VERIFY.md` records the verification of this repository: build, axioms and kernel replay.

## Results

| Result in the paper | Lean declaration | File |
| --- | --- | --- |
| Theorem 1, (i)–(iii) at one threshold | `Chiral.spontaneous_scalar_chirality` | `Chiral/PhaseTheorem.lean` |
| Theorem 1(i) | `Chiral.Phase.ordered_states` | `Chiral/Ordered.lean` |
| Theorem 1(ii), correlation bound | `Chiral.FiniteOrder.uniform_ground_correlation` | `Chiral/FiniteOrderCorrelation.lean` |
| Theorem 1(iii) | `Chiral.Spectral.energy_chain` | `Chiral/SpectralOrder.lean` |
| Theorem 2, rotation invariance | `Chiral.Resistance.planar_rotation_invariant` | `Chiral/ResistanceCartesian.lean` |
| Theorem 2, decay of two-point functions | `Chiral.Resistance.cartesian_spin_decay` | `Chiral/ResistanceCartesian.lean` |
| Theorem 2, Néel second moment | `Chiral.Resistance.neel_second_tendsto_zero` | `Chiral/ResistanceCartesian.lean` |
| Finite-graph cutwidth bound (16) | `Chiral.GraphWidth.cutwidth_gap` | `Chiral/GraphWidthLevel.lean` |

The `AKLT` and `Foundations` directories hold the modules of two supporting libraries (AKLT valence-bond states and spin representations) that these proofs import. The namespace `Chiral.Resistance` contains the proof of Theorem 2 (§6); its name refers to the logarithmic, resistance-type potential (21).

Two constants are obtained differently in Lean, and both bounds have the form the proofs use. In the softening-cost estimate (20) the coefficient m(D+1) becomes m/b, where b > 0 is a lower bound for the squared bracket moduli on a finite cubature rule with separated nodes (`Chiral.Resistance.LatticeRule`). In the cutwidth count for the torus (§5) the width 8dt²L^(d−1) + 4(3+2d)t² becomes 3(6+4d)t²L^(d−1), for a site order that lists the sites plane by plane (`Chiral.Lower.torus_cutwidth`). Neither constant appears in the theorem statements.

## Scope

The states of Theorem 1(i) are constructed in Lean as compatible families of local density matrices. Their extension to states on the norm-completed quasi-local algebra is the standard step written out in the paper and is not formalised.

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`.
