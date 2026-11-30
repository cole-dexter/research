# W(3,14) pipeline with preset points (extension of PIPELINE.md)

Used for the sub-cases Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1.H1..H4 (all ACCEPTED).

- g2.cpp: g.cpp plus extra arguments after SMAX. `+x` presets point x red (choose),
  `-x` presets it blue (candidate bit cleared), applied in order after the two anchors.
  With env DUMP=n it writes no certificate and prints the top n levels of the search tree
  to stderr with the branch point and the sizes of the red and blue subtrees: follow it to
  pick split points for a reduction (presetting along the tree's own path reproduces the
  subtree exactly, so the sizes are the sub-case sizes).
      g++ -O2 -o g2 g2.cpp
      DUMP=3 ./g2 185 12 91 101 64 800
      ./g2 185 12 91 101 64 800 -90 -84 +78 > h3.cert
- build2.py: build.py with `presets=[(x, isRed), ...]`. The initial state becomes
  choose/erase applied to the anchored state, force98 and sliced get one hypothesis
  `c x = true/false` per preset (in order, before the blue-gap hypothesis), and soundness
  uses choose_compatible / erase_compatible. consts.py is found next to the script. The
  template path /home/user/open-math-agents/proofs/Green14.W_3_14.R1.H3.R1.H1.lean is
  still hard-coded.
- gen.py k presets...: runs g2 and build2 for step H<k> of the reduction
  Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1 (ids and anchors hard-coded: edit for another leaf).
- push.sh: pushes oma/<id> and fable-notes/<id> with a notes file (ids and scratchpad
  path hard-coded: edit before reuse). Run it only between Lean checks.

Measured: 21,929 bp 6 min 3 s; 52,823 bp 11 min 18 s; 53,208 bp 11 min 17 s;
63,611 bp 13 min 19 s (tools/oma.sh check wall clock, about 2.5 min of it fixed overhead).
