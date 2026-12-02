# Strong cosmic censorship in Reissner-Nordstrom-de Sitter

**Status (2026-12-01): researched, not started. The linear problem is already claimed.**

A Zenodo preprint of 16 Nov 2026 (https://doi.org/10.5281/zenodo.24285821, pseudonymous, AI-produced,
not human-checked) claims a certified spectral gap `beta >= 3/5 > 1/2` for scalar quasinormal modes of
every angular momentum on the explicit black hole `(r_-, r_+, r_c) = (19/20, 1, 2)`, hence the failure
of the linearised (Christodoulou) strong cosmic censorship there via Hintz-Vasy.

Still open as far as we found: an unconditional nonlinear violation in spherical symmetry (needs the
l = 0 gap on an interval of masses plus a nonlinear exterior decay theorem at that rate, to feed
Rossetti / Costa-Girao-Natario-Silva); the near-extremal limit (Hintz's conjecture); independent or
formal verification of the Zenodo certificates.

## Independent audit (2026-12-01)

`audit/AUDIT.md` records our check of the Zenodo proof. No error or gap was found.
- Set-up (parameters, surface gravities, equation, exponents) re-derived exactly; agrees with the paper.
- Independent high-precision spectrum for l = 0..10: no mode violates the claim.
- The authors' certificates replay successfully (415 of 415 discs; all record files identical).
- The compact part for l <= 9 was re-proved rigorously with our own Arb code and a different method
  (argument principle on rectangles), finding exactly the simple zero at 0 for l = 0 and none otherwise.
- The non-compact parts (large frequency for l <= 39; uniform certificates for l >= 10) were
  independently re-implemented and re-proved on 2026-12-02: see `audit2/AUDIT2.md`. Every inequality
  passed with our own validated integrator (Arb), and an exact check found no gap in the dispatch over
  (l, frequency). No discrepancy with the paper. Caveats: Arb is common to the paper and both audits;
  the audit-2 code (about 1000 lines) has not itself been reviewed; the analytic lemmas were re-derived
  by hand only.
- The use of Hintz-Vasy was checked against the source.
