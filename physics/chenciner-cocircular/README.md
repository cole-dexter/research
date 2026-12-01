# Chenciner's question on centred co-circular central configurations

**Status (2026-12-01): stopped. Already claimed for every n:** hexagonmath.org/abs/2610.00526 (24 Oct 2026, AI-produced, "Rigidity of Newtonian Centered Co-Circular Central Configurations"), with a follow-up hexagonmath.org/abs/2611.00760 for homogeneous and logarithmic potentials; neither has been read or checked by us. A separate n = 7 interval-arithmetic effort (GTommei, 29 Nov 2026) also exists. See `notes.md` for what we did before learning this.

Authors: Cole Dexter and Fable 5.2.

**Question** (Chenciner; Problem 12 of Albouy-Cabral-Santos 2012). In the planar Newtonian n-body
problem, is a central configuration whose bodies lie on a circle centred at the centre of mass
necessarily the regular n-gon with equal masses? Known for n = 4 (Hampton), n = 5 (Llibre-Valls),
n <= 6 (Z. Wang); reported open for n >= 7.

**Formulation.** Bodies at `exp(i theta_j)`, masses `m_j > 0`. With `phi = theta_j - theta_i`,
`R_ij = 1/(4 |sin(phi/2)|)` and `T_ij = cos(phi/2)/(4 sin(phi/2) |sin(phi/2)|)` (antisymmetric), the
configuration is central with centre of mass at the origin iff `T m = 0` and `R m = lambda 1`.
For fixed angles this is linear in `(m, lambda)`.

**Plan for n = 7.** (1) Away from the regular heptagon, cover the 6-dimensional space of angle gaps by
boxes, each with an interval-verified infeasibility certificate: vectors `y, z` with `sum z = 0` and
`R z - T y > 0` componentwise on the box (then no positive `m` exists). Collisions are covered because
the singular terms have a favourable sign for suitable certificates. (2) Near the regular heptagon,
a local uniqueness argument (interval Newton).

**First numerics** (`numerics/`): no non-regular solution found for n = 4..20 by multi-start search;
for n = 7 every sampled non-regular configuration has a certificate, with normalised margin at least
0.05 on random configurations and about `0.075 x distance` near the regular heptagon.
