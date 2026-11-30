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
