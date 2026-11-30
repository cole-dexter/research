# W(3,14) leaf pipeline (worker C)

Produces a kernel-checkable proof file for an anchored leaf
`c r1 = red, c r2 = red, blue strictly between, board N` of Green14.W_3_14,
reusing the verifier of the merged proof proofs/Green14.W_3_14.R1.H3.R1.H1.lean
(by Genbox) with constants regenerated for the board size.

    g++ -O2 -o g g.cpp
    ./g N HEUR r1 r2 GATEFUEL SMAX > leaf.cert     # HEUR 6 or 12, GATEFUEL 64, SMAX 800..2500
    python3 -I build.py "build('leaf.cert','proofs/<id>.lean',N,r1,r2,'OMAReductions.R_<reduction>','OMA.W314C','<target Prop>','  intro c anchor red blue\n  exact OMA.W314C.sliced c anchor red blue\n')"

build.py reads the template from an upstream checkout at
/home/user/open-math-agents/proofs/Green14.W_3_14.R1.H3.R1.H1.lean (edit the path).
d.cpp only counts branch points for a heuristic (./d N HEUR r1 r2 LIMIT).

Measured branch points (stderr of g): (185;91,103) 90,176 -> 268 KB file, ACCEPTED,
20 min 22 s wall for tools/oma.sh check. (185;91,105) 113,516. (185;91,101) 191,574.
(185;91,102) 175,275. (185;91,104) 159,582. (181;88,96) 170,265. (181;88,97) 191,743.
Kernel time is about 13.5 s per 1000 branch points, so leaves above roughly 120k branch
points need a sub-case reduction (fix one more point red / blue) to stay under 30 minutes;
file size is about 2 hex characters per branch point plus 60-90 KB.

## Multi-leaf extension (worker for leaf R1.H1.R1.H3.R1.H4)

g2.cpp = g.cpp plus preset points after SMAX (`r86` = choose red, `b74` = clear candidate), applied
in order after the two reds; `DUMP=4 ./g2 ...` prints the top of the search tree with subtree sizes on
stderr, which gives exact leaf sizes for a reduction (leaves of the tree partition the count).
build2.py builds one proof file holding several certificates (one per leaf of a disjunctive
hypothesis `(A) ∨ (B ∧ C) ∨ ...`, conjuncts in preset order):

    python3 -I build2.py "build('proofs/<id>.lean',185,91,102,'OMAReductions.R_<red>','OMA.W314D','OMA.R_<red>.H2',[['b86','r74'],['b86','b74','r88']])"

It expects g2 compiled next to it and a hypothesis of shape `∀ c, c r1 = true → c r2 = true → <group> → (∀ q, ...) → ...`.
Measured on the cloud container: 78.7k branch points 13 min 35 s, 80.9k 13 min 20 s, 84.1k 12 min 56 s,
91.2k 13 min 54 s (about 9 to 10 s per 1000), all ACCEPTED.
