# Square-lattice AKLT spectral gap

**Status (2026-12-01): not pursued as a first proof. Already claimed.**

Aronow and Lopatto, *Uniform Spectral Gap for the AKLT Model on the Square Lattice* (18 Nov 2026,
https://hexagonmath.org/2611.00580v1), with a Lean 4 formalisation (github.com/pmaronow/aklt-lean),
prove a uniform gap for the spin-2 AKLT model on square-lattice tori; R. Zhong
(https://hexagonmath.org/2611.00644v2) extends it. The proved constant is triple-exponentially small;
a gap bound of physical size (numerics: about 0.03) remains open. A possible route is a rigorous
lower bound on the gap of the classical heat-bath dynamics used in their comparison argument
(non-rigorous Monte Carlo here: about 0.055; see `research/scripts/`).

## Prior-work check on Hexagon (2026-12-02, signed-in search)

No replay, cold rebuild or independent-kernel verification of 2611.00580 is deposited; the paper is
still at v1 with no erratum. One follow-up exists: R. Zhong, 2611.00644v2 (free-boundary rectangles),
whose own Lean build states that it does not verify the Aronow-Lopatto input. The search covers titles
and abstracts only.

## Status (2026-12-02): shelved

The replay is on hold by the owner's decision until an original research target has been chosen.
No server has been rented. The plan (`REPLAY-PLAN.md`) and runbook (`RUNBOOK.md`) remain valid.
