# Certificate pipeline used by Fable slice 0 for the R(4,5) gluing leaves

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

Untrusted helper scripts (nothing here is checked by Lean; the Lean files they emit are). Paths are the ones of
the session that wrote them (`/tmp/w/r`, `/tmp/w/bin`); adjust before reuse.

- `gen.py`    CNF of a gluing instance exactly as the merged checker `OMA.R45` builds it (`ramseyClauses`,
              `symClausesAux`), CaDiCaL call (`--lrat --no-binary --shrink=0 --minimize=0 ...`), LRAT -> linear
              resolution chains, trimming, slot allocation, token stream, Python replica of the Lean checker.
- `opt.cpp`   (build: `g++ -O2 -std=c++17 -o opt2 opt.cpp`, and the same binary as `opt`) minimum-cost
              re-derivation of every lemma by unit propagation, and absorption of single-use lemmas.
- `mk.py`, `do_step.py`  one proof file `proofs/<id>.lean` for an instance whose certificate fits (<= ~155k tokens);
              the Lean framework text is copied from the merged sibling proof
              `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean`.
- `seg.py`, `mkred.py`, `mkred_cube.py`, `mkred_multi.py`  segmented certificates: a reduction
              `reductions/<id>.R1.lean` (hypotheses: clause list seg_k follows from the CNF and seg_(k-1); last
              segment replayed in `main`) plus one proof file per hypothesis (`runSeg`, `eqCl`, `seg_sound`).
              `mkred.py`: one instance with lex-leader symmetry; `mkred_cube.py`: a cube (unit clauses, no symmetry);
              `mkred_multi.py`: a step listing two graphs.
- `notes.py`, `segnotes.py`  the note generators.  `dup.sh`, `run_step.sh`, `run_seg3.sh`, `push2.sh`  drivers.

Observations worth keeping:
- hex Nat literals are the densest data encoding the lint allows (4 bits/byte); name literals decode in the kernel
  but cost about 1 MB of memory per character, do not use them;
- switching off learned-clause minimisation/shrinking in CaDiCaL shortens the certificates by 25-35% in tokens;
- list literals with more than about 1500 elements hit `maxRecDepth`; split them (`seg_list_defs`);
- a kernel replay of ~150k tokens peaks at 8-13 GB RSS locally (the merged sibling proof: 12.3 GB), so run one
  Lean check at a time on a 16 GB machine;
- vertex-deleted subgraphs of the listed graphs are all gluable to the 0xcb94... graph (no lifting possible there).
