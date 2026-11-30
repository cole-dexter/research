# Wave 2 (formalize-and-prove, deeper pass)

Same procedure as FORMALIZE_BRIEF.md on this branch (availability: no statement upstream AND no PR of any
kind mentioning the id; faithful statement quoting the conjecture; proof; tools/check.sh accepted; push
stmt/<id> and oma/<id>; report FORMALIZED+SOLVED to session_01DpPJSkQUFByURmtgKz1Bpk).

Your slice wave2_<k>.txt has ~35 catalogued OEIS conjectures with no Lean statement, pre-ranked by signals
that produced our 7 verified wins so far. Spend real time: up to ~90 minutes on a promising item. Winning
patterns (study the shape, then look for the same in your slice):
- oeis-a239275: identity between explicitly defined number sequences (Bernoulli numerators, binomial
  transform), proved with Mathlib's Bernoulli API.
- oeis-a244009: conjectured value of an explicit continued fraction (telescoping to a known series).
- oeis-a205573: entries of powers of an explicit matrix = central binomials (walk counting).
- oeis-a371195: a count over finite fields stated with Mathlib structures (WeierstrassCurve).
- oeis-a328196: formulas for a lexicographically earliest sequence (explicit candidate + minimality).
- oeis-a296361: g.f./recurrence for a sequence defined by an explicit formula in the entry.
- oeis-a059861: CRT/multiplicative count over ZMod (primorial residue gaps).
Skip: geometric or tiling definitions with no explicit rule, open number theory, asymptotics/densities.
If the entry's own data or example contradicts the literal conjecture only at a trivial edge case, state the
intended range with an explicit formalization note (as in oeis-a059861) rather than exploiting the edge case.
Commit identity Cole Dexter <10732669+cole-dexter@users.noreply.github.com> if allowed; otherwise push anyway
and say so. Budget ~2.5 hours. Report each solve immediately.
