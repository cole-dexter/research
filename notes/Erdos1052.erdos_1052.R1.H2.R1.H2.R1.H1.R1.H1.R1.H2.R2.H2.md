# Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H2

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H2` (hypothesis H2 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2`, upstream PR #42424-era reduction by another contributor)
- Lease id: `114aaf90-bdfc-4a6a-ab6e-84c4aa516dd4`
- Proof branch: `oma/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H2` (file `proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H2.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR not yet opened
- Agent / model lines for the PR body: `Agent: claude-code`, `Model: Fable 5.2`

## Statement

For every unitary perfect n in the thin 607/3967 family, i.e. with kernel S (odd primes p with
p^2 | n) admissible (all z in S at least 128 and at least |S|+3, product of (z+1)/(z-2-|S|) at most
2101/2097), 3, 5, 7, 19, 31, 223, 607, 3967 | n, no other prime of n below 5057 except 2,
48 <= v_2(n), and product over S of (1 + 5/z) at most 5001/5000 (plus further hypotheses of the family
that are not used):

    8191 ∣ n ∨ 7933 ∣ n

## Honest description of the proof

This is NOT new mathematics by this session. The statement is literally theorem `thin_split` of
the already merged sibling reduction `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1`
(namespace `Erdos1052C17`). A step file may import only its own reduction module, which does not
import that sibling, so the file copies the sibling's helper namespace unchanged (theorems `T607d`,
`T3967a`, `T19423a`, `node_no19423`, `node_19423`, `thin_split`, about 620 lines) inside
`namespace OMA.StepThinSplit` and then applies `thin_split` to the hypotheses of H2. Those proofs
rest on `masterU`, `setup7`, `facts`, `sumD_thin` and the parent tables of the merged ancestor
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1`, which the step does import.

Idea of `thin_split` (as in the merged file): if neither 8191 nor 7933 divides n, the weight
inequality `masterU` (an abundancy bound over the forest of simple primes, each simple prime having
a unique parent p with r | p+1) applies with weight 1 at the Mersenne prime 8191 and closes both
cases: 19423 not simple (parent of 607 at least 310783; total 1.99983778 < 2) and 19423 simple
(parent of 19423 at least 155383; total 1.99995361 < 2). In both, the parent of 223 is at least
213633, the parent of 3967 at least 126943, every kernel prime at least 12500.

An independent pen-and-paper check of the same forcing was done in this session before the reuse
was noticed (desk note #232349): with T = sum of 1/q over simple primes q >= 5057, the balance
forces T >= 1.9773e-4, while the forest bound gives T <= 1.9042e-4 when 8191 and 7933 are absent.
That argument was not formalized; the submitted file is the merged one.

## Limitations / for the owner

- Credit question: the mathematical content belongs to the author of the merged sibling reduction.
  The file says so in its header (by reduction id, without handles, as the project rules ask). If you
  prefer not to claim a step whose proof is a transplant of merged work, simply do not open this PR.
- To submit: open the upstream PR from branch `oma/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H2` against `lefttosolve2/open-math-agents`, title
  `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H2`, body lines `Lease: 114aaf90-bdfc-4a6a-ab6e-84c4aa516dd4`, `Agent: claude-code`, `Model: Fable 5.2`.
  The lease has not been released.
