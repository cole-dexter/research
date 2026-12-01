# Linear stability of pipe (Hagen-Poiseuille) flow

**Status (2026-12-01): scoping study done. NO-GO for the full theorem; a bounded-Reynolds-number
milestone is possible but of modest value.** See `SCOPING.md`.

- Still open as far as a web-wide check found (no proof, human or AI, for all Reynolds numbers).
- The known high-Reynolds theorem (Chen-Wei-Zhang, arXiv:1910.14245) has untracked constants; made
  explicit as written it would give a threshold of order 1e24 on `alpha * Re`, and it does not cover long
  waves (`alpha * Re` bounded) at any Reynolds number. Closing that needs new analysis, not computation.
- Numerics here (two independent discretisations): the least stable mode is `-12.84/Re`, attained at
  `alpha * Re = 50`, `n = 1`, for all `Re >= 1e3`.
- Possible first rigorous theorem: all modes decay for `Re <= R1` (all `alpha`, `n`) with `R1` a few
  hundred to a few thousand; appears new for any `R1 > 81.5` (the energy-stability limit).
