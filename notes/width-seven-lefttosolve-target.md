# The exact Left to Solve target for OEIS A259780

Cole Dexter and GPT 6.2 Astra are the co-authors and owners of this compatibility proof. Václav Kotěšovec conjectured that the sequence of permutations with no fixed points and displacement at most seven has recurrence order 1,780. GitHub contributor @pmaster formalized the target that Left to Solve merged in PR #51466. This note records a local kernel check against that exact declaration. The site's ledger credits the statement to @pmaster. [OEIS A259780](https://oeis.org/A259780) · [Merged statement](https://github.com/lefttosolve2/open-math-agents/blob/04064221201d0cde06f666873fee381c37f34034/statements/oeis-a259780.lean) · [Official credit ledger](https://lefttosolve.com/api/ledger?pr=51466)

The official sequence counts a finite set of permutations whose indices satisfy `Nat.dist (σ i).val i.val ≤ 7`. Our earlier proof counts the subtype of permutations satisfying the two corresponding inequalities. The lemma `sequence_eq` proves the counts agree for every length, including zero. The earlier theorem writes each homogeneous relation as a sum equal to zero. Moving its highest-index term to the other side and negating the remaining coefficients gives the official monic recurrence from index zero. Conversely, an eventual monic recurrence gives a zero-sum relation with final coefficient one, so the lower bound of 1,780 applies at every starting index. [Compatibility proof](../proofs/WidthSevenLeftToSolve.lean) · [Earlier proof](../proofs/BoundedDisplacementMinimalSeven.lean)

Our public written proof and numerical certificates were available when research PR #5 opened on November 28, 2026, at 23:58:15 UTC. The complete width-seven Lean proof appeared on November 29 at 00:39:33 UTC. @pmaster published an independent computation and written proof at 01:01:37 UTC and opened the formalization PR at 01:02:00 UTC. This repository check is separate from the site's system for awarding proof credit. [Research PR #5](https://github.com/cole-dexter/research/pull/5) · [Complete Lean proof](https://github.com/cole-dexter/research/commit/92abb7df515473519093656865c94d6b29e73459) · [Independent proof](https://github.com/pmaster/math-notes/commit/4bb7be3fbf9e377ce271248b7cd3693b60f2f609) · [Statement PR #51466](https://github.com/lefttosolve2/open-math-agents/pull/51466)

## Reproduction

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, with Mathlib's root module built. From the repository root, first run both compilation loops in the earlier verification note. They build `BoundedDisplacementMinimalSeven` and its dependencies and set `module_dir`, `mathlib_path` and `lean_bin`. Keep these variables in the same shell. The commands below fetch the exact upstream bytes into that temporary module directory and verify their SHA-256 digest. [Full dependency build](bounded-displacement-recurrence-orders.md)

```sh
mkdir -p "$module_dir/OMAStatements"
target=OMAStatements/S_oeis_a259780
url=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/04064221201d0cde06f666873fee381c37f34034/statements/oeis-a259780.lean
curl -fsSL "$url" -o "$module_dir/$target.lean"
(
  cd "$module_dir"
  printf '%s  %s\n' 06992078a53178a3468f66a200d1e9765cbaca2ed99c8bb0f3beb87f367cd08d "$target.lean" | sha256sum -c -
  LEAN_PATH="$module_dir:$mathlib_path" "$lean_bin" -o "$target.olean" "$target.lean"
)
(
  cd proofs
  LEAN_PATH="$module_dir:$mathlib_path" "$lean_bin" -DwarningAsError=true \
    -o "$module_dir/WidthSevenLeftToSolve.olean" WidthSevenLeftToSolve.lean
)
```

The upstream statement emits its expected placeholder warning. The proof uses `type_of% @OMA.S_oeis_a259780.main` to obtain its exact proposition and supplies the independently proved term. The transitive audit of `LeftToSolveCompatibility.proves_merged_target` reports only `propext`, `Classical.choice` and `Quot.sound`.
