# Square-lattice AKLT spectral gap

**Status (2026-12-01): not pursued as a first proof. Already claimed.**

Aronow and Lopatto, *Uniform Spectral Gap for the AKLT Model on the Square Lattice* (18 Nov 2026,
https://hexagonmath.org/2611.00580v1), with a Lean 4 formalisation (github.com/pmaronow/aklt-lean),
prove a uniform gap for the spin-2 AKLT model on square-lattice tori; R. Zhong
(https://hexagonmath.org/2611.00644v2) extends it. The proved constant is triple-exponentially small;
a gap bound of physical size (numerics: about 0.03) remains open. A possible route is a rigorous
lower bound on the gap of the classical heat-bath dynamics used in their comparison argument
(non-rigorous Monte Carlo here: about 0.055; see `research/scripts/`).
