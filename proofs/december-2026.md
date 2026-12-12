# Formal contributions merged in December 2026

[Lean guide](README.md) · [Research index](../research-index.md) · [Earlier inventory](../ROOT_RESULTS.md)

This page records eight contributions by Cole Dexter and the named collaborators. Each merge links to the public review and the upstream source at the merge commit. Acceptance of Lean code does not establish novelty, peer review or a complete solution of every part of the original question.

## MathOverflow formalizations

December 7 · Cole Dexter and Opus 5.5. The local files reproduce the merged proof sources. The linked statement and its imports define what each Lean file proves. To replay one, use the linked upstream revision with its matching `OMAStatements` modules and toolchain.

All five files replayed with Lean 4.33.1 and [Mathlib at revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The four proofs use `OMA.solution` and the counterexample to Question 48750 uses `OMA.disproof`. Each declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. These checks concern the linked formal statements.

For example, save the linked statement for Question 224818 as `OMAStatements/S_mo_224818.lean` in a clean directory. With the matching Lean and Mathlib environment active, copy the local proof into that directory and run the following commands. The statement file contains a placeholder by design. Inspect the final axiom report for the proof declaration.

~~~sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o OMAStatements/S_mo_224818.olean OMAStatements/S_mo_224818.lean
cp mo-224818.lean replay.lean
printf '\n#print axioms OMA.solution\n' >> replay.lean
lean replay.lean
~~~

### When a statistic admits a Stein pair

An integrable measurable statistic of an exchangeable real vector admits a Stein pair exactly when its mean is zero. The construction mixes identical and independent copies with equal probabilities.

[MathOverflow 224818](https://mathoverflow.net/questions/224818) · [Statement](https://github.com/lefttosolve2/open-math-agents/blob/256ae267e43ec75fca320fb53ce199f47f3df3f3/statements/mo-224818.lean) · [Local proof](mo-224818.lean) · [Upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/256ae267e43ec75fca320fb53ce199f47f3df3f3/proofs/mo-224818.lean) · [Merge #220092](https://github.com/lefttosolve2/open-math-agents/pull/220092)

### Gaussian marginals do not determine the law of the maximum

Two Gaussian pairs have the same individual distributions and different probabilities that the maximum exceeds the common mean. The construction works for any two distinct positive standard deviations.

[MathOverflow 106051](https://mathoverflow.net/questions/106051) · [Statement](https://github.com/lefttosolve2/open-math-agents/blob/997482a51a04baf522e14b75f4ee2c4462a05a4e/statements/mo-106051.lean) · [Local proof](mo-106051.lean) · [Upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/997482a51a04baf522e14b75f4ee2c4462a05a4e/proofs/mo-106051.lean) · [Merge #219933](https://github.com/lefttosolve2/open-math-agents/pull/219933)

### Continuity of the minimum Sobolev energy at a moving split

For smooth data on the unit interval, the infimum of the sum of the fitting and derivative energies varies continuously as the interior split point moves. This addresses the first question in the source post.

[MathOverflow 254585](https://mathoverflow.net/questions/254585) · [Statement](https://github.com/lefttosolve2/open-math-agents/blob/8659b3a104a25694e9fd05f8fc02e17ce68a8de3/statements/mo-254585.lean) · [Local proof](mo-254585.lean) · [Upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/8659b3a104a25694e9fd05f8fc02e17ce68a8de3/proofs/mo-254585.lean) · [Merge #219883](https://github.com/lefttosolve2/open-math-agents/pull/219883)

### Vanishing exponential coefficients of a Drinfeld module

Over each finite field, a rank-two Drinfeld module has an exponential series whose coefficients vanish at every odd index.

[MathOverflow 410490](https://mathoverflow.net/questions/410490) · [Statement](https://github.com/lefttosolve2/open-math-agents/blob/5075d58cef5a7b961286cce6797579705445790d/statements/mo-410490.lean) · [Local proof](mo-410490.lean) · [Upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/5075d58cef5a7b961286cce6797579705445790d/proofs/mo-410490.lean) · [Merge #219470](https://github.com/lefttosolve2/open-math-agents/pull/219470)

### A counterexample to the norm-kernel description of elliptic anisotropic tori

For a cyclic extension of finite fields of degree six, the formalized rational cocharacter criterion gives an elliptic anisotropic subtorus that is not a relative norm kernel.

[MathOverflow 48750](https://mathoverflow.net/questions/48750) · [Statement](https://github.com/lefttosolve2/open-math-agents/blob/9495060ec76e38fb3c1ddb743650dbdbc0af9feb/statements/mo-48750.lean) · [Local proof](mo-48750.lean) · [Upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/9495060ec76e38fb3c1ddb743650dbdbc0af9feb/proofs/mo-48750.lean) · [Merge #219373](https://github.com/lefttosolve2/open-math-agents/pull/219373)

## Ramsey reductions

December 10 · Cole Dexter and Fable 5.2. These subdivisions of cases in a formal proof of $R(4,5)$ leave their child cases to be checked. The three Lean files were already present in this archive.

### Ramsey R(4,5) case H1–H2, two-way split

Reduces the H2 case under the H1 branch to two Boolean subcases. Each requires a separate unsatisfiability proof.

[Subcase](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2) · [Local reduction](RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.lean) · [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/9f7be716020de9b947700b454492c058b8c8b349/reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.lean) · [Merge #124464](https://github.com/lefttosolve2/open-math-agents/pull/124464)

### Ramsey R(4,5) case H4–H1, three-way split

Reduces the H1 case under the H4 branch to three Boolean subcases. Each requires a separate unsatisfiability proof.

[Subcase](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1) · [Local reduction](RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.lean) · [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/1c3afc8ffc9173c338e7f88c5ff9335e2dc2031a/reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.lean) · [Merge #124489](https://github.com/lefttosolve2/open-math-agents/pull/124489)

### Ramsey R(4,5) case H4–H3, two-way split

Reduces the H3 case under the H4 branch to two Boolean subcases. Each requires a separate unsatisfiability proof.

[Subcase](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3) · [Local reduction](RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1.lean) · [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/77c7b37440340097955fe1f022dc8203f5761dfc/reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1.lean) · [Merge #124499](https://github.com/lefttosolve2/open-math-agents/pull/124499)
