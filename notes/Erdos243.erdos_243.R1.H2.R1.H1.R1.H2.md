# Erdos243.erdos_243.R1.H2.R1.H1.R1.H2

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: Erdos243.erdos_243.R1.H2.R1.H1.R1.H2
- Lease: none
- Proof branch: oma/Erdos243.erdos_243.R1.H2.R1.H1.R1.H2 (file proofs/Erdos243.erdos_243.R1.H2.R1.H1.R1.H2.lean)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/53284 — MERGED upstream on 2026-11-29 03:27 UTC

## Statement

Let a, c, d be sequences of natural numbers with a strictly increasing, c and d positive,
c(n+1) + d(n) = a(n) c(n) and d(n+1) = a(n) d(n) (so c(n)/d(n) is the tail of a reciprocal
sum), and with vanishing relative increments: for every k, eventually
k |c(n+1) - c(n)| < c(n). Write D(n) = a(n)^2 - a(n) + 1 - a(n+1) for the Sylvester defect
and A(n) = a(n+1) + a(n) - 1. Assume the mixed near-Sylvester regime: D(n) >= 0 eventually,
D(n) = 0 infinitely often, D(n) > 0 infinitely often, and k D(n) < A(n) eventually for every k.
Then c does not tend to infinity. (In fact the hypotheses are contradictory.)

## Attribution

The reduction tree for Erdos 243 (steps R1, R1.H2.R1, R1.H2.R1.H1.R1) is by rickmanelius;
it follows Koizumi's pseudo-greedy analysis (arXiv:2504.05933). This proof uses the public
theorem stationaryTail from the R1 reduction file. The argument below was found for this step.

## Proof idea

Put e(n) = c(n+1) - c(n). Eliminating d gives
c(n+2) = (a(n+1) + a(n)) c(n+1) - a(n)^2 c(n). At an index with D(n) = 0 we have
a(n+1) + a(n) = a(n)^2 + 1, hence e(n+1) = a(n)^2 e(n).

1. Growth of a. The near-Sylvester hypothesis with k = 2 reads 2 D(n) < A(n). Once
   a(n) >= 8 (true for n >= 8 since a is strictly increasing) this forces
   a(n+1) >= 4 a(n). So a(M+j) >= 8 * 4^j for a suitable M.
2. Growth of c. Vanishing relative increments with k = 1 give c(n+1) < 2 c(n) for
   n >= M, so c(M+j) <= 2^j c(M).
3. Pick an exact Sylvester index n = M + j with j > c(M) (there are infinitely many).
   - If e(n) = 0, stationaryTail makes the whole tail stationary and exactly Sylvester,
     contradicting D > 0 infinitely often.
   - If e(n) is nonzero, |e(n+1)| = a(n)^2 |e(n)| >= a(n)^2, and k = 1 at index n+1 gives
     |e(n+1)| < c(n+1). Thus 64 * 16^j <= a(n)^2 < c(n+1) <= 2^(j+1) c(M), i.e.
     32 * 8^j < c(M) <= j < 8^j, a contradiction.

The hypothesis that c tends to infinity and the eventual inequality D >= 0 are not used.

## What is original

The observation that in the mixed regime the exact Sylvester indices alone give a
contradiction through the size comparison a(n)^2 versus c(n+1); the reduction author
described both leaves of R1.H2.R1.H1.R1 as the core of the problem.

## Limitations

This closes only the mixed leaf H2 of Erdos243.erdos_243.R1.H2.R1.H1.R1. The sibling H1
(D(n) > 0 for all large n) and the oscillating leaf Erdos243.erdos_243.R1.H2.R1.H2 remain
unproved here (no upstream PR for either at the time of writing). The construction step R1.H1
is already merged. The root Erdos 243 is not closed by this file.
