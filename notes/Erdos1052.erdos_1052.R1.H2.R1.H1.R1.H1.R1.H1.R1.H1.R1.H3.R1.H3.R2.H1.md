# Erdős 1052 step: kernel `3^5`, `2^33 | v2(n)`, `367 | n` and `5503 | n` — no such unitary perfect number with `v2(n) ≥ 64`

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H1`
- What it is a step of: hypothesis H1 of the reduction
  `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2` (by @mattdorman, upstream PR #43893), in the
  tree of reductions of Erdős Problem #1052 (finiteness of unitary perfect numbers).
- Lease id: `fb08ce76-1372-45a5-8373-c0e4d69e4600`
- Branch: `oma/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H1` on the owner fork
  (commit `3f08a32947c11d1c4a4f1d3462064d4032c7754c`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/56313 (verdict pending)
- File: `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H1.lean`

## Statement

There is a bound `A` such that every unitary perfect number `n` with

- 3 the only odd prime whose square divides `n`, and `v3(n) = 5`,
- `2^33 | a` where `a = v2(n)`, and `a` not an odd multiple of `2^117`,
- each of `11, 23, 31, 43, 61, 367, 5503` dividing `n`, and not both `5 | n` and `17 | n`,
- no simple odd prime `p` with `61 | p + 1`, and none other than 61 with `31 | p + 1`,
- a simple odd prime `R` with `R ≡ 2 (mod 3)`, `R ≥ 2^34 + 1`, `R | 2^a + 1`, such that the numbers `q + 1` for the
  simple odd primes `q` outside `{11, 23, 31, 43, 61, 367, 5503, R}` hold at most two factors of 3 in total,

has `a ≤ A`. The file proves it with `A = 63`: assuming `a ≥ 64` it derives a contradiction, so (as `2^33 | a`) no such
`n` with `a > 0` exists. The hypotheses `a` not an odd multiple of `2^117` and not (`5 | n` and `17 | n`) are not used.

## Proof idea

Same method as the sibling step H4 (see the note for `...R2.H4`): the exact frontier search of @aroth01 for the
kernel `3^5`, with the one change that makes it terminate when `a` is even. The root `R | 2^a + 1` with `2^33 | a` is
`1 mod 2^34` (`root_mod`). The forced primes contribute exactly two factors of 3 (`11 + 1 = 12`, `23 + 1 = 24`; the
others, `32, 44, 62, 368, 5504`, none), so with the hypothesis a set of simple primes none of which is `1 mod 2^34`
has at most four factors of 3 in the product of its `p + 1` (field `hR`). A candidate that would bring the product over
`X` and itself to `3^5`, with neither it nor a member of `X` equal to `1 mod 2^34`, is therefore left out of the
candidate lists.

Start state: `X = [5503, 43, 11, 23, 367, 31, 61]`, `Y = [3]`, `N = 3`. The search closes in 72,907 steps, cut into
116 kernel evaluations (`decide +kernel`). Sections 1 to 6 and `root_mod` are identical to the H4 file; only the
pieces and the derivation of the context in `step_proof` differ (the forced primes are put into `P` from the
divisibility hypotheses, and the budget of 3 is computed from the value `50922893869056` of the product of the
`p + 1` over the seven forced primes, which is divisible by `9` and not by `27`).

## Verification

- `python3 -I tools/lint.py` ok; `tools/oma.sh check` (via `/home/user/oma-tools/check.sh`) printed ACCEPTED; axioms
  within `propext`, `Classical.choice`, `Quot.sound`.
- Local check time 27 minutes 10 seconds (26 minutes of CPU) on the shared machine while another Lean process was
  running; peak anonymous memory about 8 GB.

## Honest limitations

- The checker allows 30 minutes for the submission. 27 minutes locally is a thin margin: if the upstream machine is
  slower the check will end in a timeout, not in a wrong verdict. The remedy would be a faster candidate enumeration
  or a split of the step by a reduction; the mathematics does not change.
- A reduction of this step by @MrSeizy (`...R2.H1.R1`, PR #51848) was closed upstream; this file proves the step
  directly and does not use it.
- The sibling H3 was merged upstream by someone else; H2 (`367 | n`, `5503 ∤ n`) needs about 141,000 steps with this
  method, too long for one file, and no reduction of it is on upstream main.
- The soundness development is @aroth01's, reused with credit; the new mathematics is the use of the Fermat-root
  congruence to recover the four-factor ledger when `a` is even.
