# Agent a5b83a04f6d6febc6

## Task

Task: port an existing, checker-accepted Lean 4 proof of OEIS A353657 (Left to Solve problem oeis-a353657) so that it proves a DIFFERENT formal statement of the same conjecture, written by another contributor in their statement PR #78169 on lefttosolve2/open-math-agents.

Files:
- Our statement (already proved): /tmp/claude-0/stmt_oeis-a353657.lean
- Our accepted proof of it: /tmp/claude-0/proof_oeis-a353657.lean (explicit Fibonacci families; every greedy step is a linear Fibonacci inequality closed with Nat.fib_add_two / omega)
- Their statement (target): /tmp/claude-0/stmt_sudh_a353657.lean. It uses gFib/gLucas defined by Finset sups over range, Lucas as fib(k-1)+fib(k+1), and a fuel-based alternating count cnt. Read its theorem main exactly (offsets, fuel argument, Int vs Nat).
- Workspace: make /tmp/claude-0/work/a353657sp/. Checker copy: create /tmp/claude-0/vsp353 by: mkdir -p /tmp/claude-0/vsp353/proofs; cp -r /home/user/open-math-agents/tools /tmp/claude-0/vsp353/tools; ln -s /home/user/open-math-agents/data /tmp/claude-0/vsp353/data; ln -s /home/user/open-math-agents/reductions /tmp/claude-0/vsp353/reductions; cp -as /home/user/open-math-agents/statements /tmp/claude-0/vsp353/statements; then cp /tmp/claude-0/stmt_sudh_a353657.lean /tmp/claude-0/vsp353/statements/oeis-a353657.lean (replace any symlink first with rm -f).

Rules (the Left to Solve checker enforces them): proof file proofs/oeis-a353657.lean must start with `import OMAStatements.S_oeis_a353657`, then helpers in their own namespace, then `open OMA.S_oeis_a353657 in` / `theorem OMA.solution : type_of% @OMA.S_oeis_a353657.main := by ...`. No sorry, admit, axiom, native_decide; no # commands, macro, attribute, notation; NO double-quote character anywhere (comments included); under 512 KiB; checks in under 30 minutes.

Environment: export PATH=$HOME/.elan/bin:$PATH OMA_AGENT=claude-code OMA_MODEL='Opus 5.5' OMA_FC=/home/user/open-math-agents/.oma/formal-conjectures. For scratch compiles (a file starting with import Mathlib plus a verbatim copy of their definitions): /tmp/claude-0/lean.sh bash -c 'cd /home/user/open-math-agents/.oma/formal-conjectures && lake env lean /path/to/scratch.lean'. Final check: cd /tmp/claude-0/vsp353 && flock /tmp/claude-0/check.lock ./tools/check.sh proofs/oeis-a353657.lean (copy your proof to /tmp/claude-0/vsp353/proofs/oeis-a353657.lean first); the JSON verdict must be accepted. Never modify /home/user/open-math-agents (no git commands there). One Lean process at a time beyond the slot wrapper.

Approach: prove agreement lemmas between their cnt-based count (with enough fuel; check what fuel their main uses) and the explicit values your families need, or redo the family computations directly with their definitions (gFib n for n in the relevant ranges equals the expected Fibonacci number; prove via Finset.sup characterization). Test numerically in Python first against THEIR exact definitions that the same families work.

When accepted, push ONLY that file to the fork: cd /home/user/oma-push && git fetch -q origin main && git checkout -q -B oma/oeis-a353657-sp origin/main && cp <your proof> proofs/oeis-a353657.lean && git add proofs/oeis-a353657.lean && git -c user.name='Cole Dexter' -c user.email='10732669+cole-dexter@users.noreply.github.com' commit -q -m 'proof: oeis-a353657' -m 'Co-Authored-By: Opus 5.5 <noreply@github.com>' && git -c push.negotiate=true push -q -u origin oma/oeis-a353657-sp; git checkout -q --detach origin/main. (Use flock /tmp/claude-0/push.lock around the git operations in /home/user/oma-push.)

Return: whether accepted and pushed, the branch, the check time, and any faithfulness concern about their statement (it must faithfully state: a(n)=0 for infinitely many n, and a unbounded above and below, with a(n) = A353655(n) - A353656(n), offset 1). If their statement is wrongly formalized, do not exploit it; report instead.

## Final report

(no final text)
