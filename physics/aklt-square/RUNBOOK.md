# Runbook: independent verification of the square-lattice AKLT Lean proof (Levels A and B)

See `REPLAY-PLAN.md` for scope, resources and cost. This file is the operating procedure.
Target: `github.com/pmaronow/aklt-lean`, tag `v1.0`, commit `375f0e0866644630e61dd77324c3b8a8d34e8ef7`.

## 0. Server

Two options (decided 2026-12-01: a Hetzner Cloud project `research` exists and an API token is configured):
- Hetzner **Cloud CCX63** (48 dedicated vCPU, 192 GB RAM, 960 GB disk; about EUR 1.61 per hour, capped at about EUR 1,007 per month). Available immediately through the API. Enough for Level A; Level B is at risk on memory.
- Hetzner **dedicated AX162-2** (below): more memory (256 GB), EUR 842.30 per month or 1.3498 per hour plus EUR 419 set-up (2026-12-01), but ordered by hand in Hetzner's dedicated-server console.

Hetzner dedicated **AX162-2** (https://www.hetzner.com/dedicated-rootserver/ax162/; AMD EPYC 9454P, 48 cores / 96 threads, 256 GB DDR5 ECC, 2 x 1.92 TB NVMe).
- OS: **Ubuntu 24.04 LTS**, default software RAID is fine (RAID 0 gives more space; RAID 1 is safer and
  1.9 TB is still ample).
- Optional but worth considering at order time: **512 GB RAM**. Level B's memory need is unmeasured;
  256 GB is the authors' own planning figure for the build, not for the full export.
- Nothing else is needed (no GPU, no extra IPs).

## 1. How the work is driven

The cloud session that wrote this cannot reach the server over SSH. Two ways to proceed; either works.

- **(a) Run Claude Code on the server.** Install it there, start it in `~/aklt-replay`, and give it this
  repository (`git clone https://github.com/cole-dexter/research`); the prompt is
  "Follow physics/aklt-square/RUNBOOK.md from step 2 and keep a log in ~/aklt-replay/logs".
- **(b) Remote Control.** Run `claude remote-control` on the server inside `~/aklt-replay` and add that
  folder to the Remote Control list, so the existing session can attach to it.

Long steps must run inside `tmux` so they survive disconnects.

## 2. Bootstrap (about 30 minutes)

    git clone https://github.com/cole-dexter/research ~/research
    bash ~/research/physics/aklt-square/replay/bootstrap.sh

It installs packages and the pinned Lean toolchain, checks out `v1.0`, downloads and checksums the
release inputs (about 7 GB), fetches the Mathlib cache, and builds the hand-written part.
Stop and report if any checksum fails.

## 3. Level C: statement audit (no compute)

Read `Challenge.lean` (161 lines, Mathlib only) against Definition 3.1 and the main theorem of the
paper (`manuscript/`), and `docs/STATEMENT-NOTES.md`, `docs/FIDELITY.md`. Record in
`logs/10-statement-audit.md`: the Hilbert space, the Hamiltonian, the lattice and boundary conditions,
what "gap" means in the formal statement, the quantifiers on the torus sizes, and any discrepancy with
the paper's Theorem. Run `python3 scripts/make_challenge.py --check`.

## 4. Level A: cold rebuild from numeric inputs (6-8 hours)

    cd ~/aklt-replay/aklt
    export PATH="$HOME/.elan/bin:$PATH"
    # the driver wants the Palomar verifier checkout; see docs/ and scripts/cold_verify.py for the exact pin
    bash scripts/cold-verify.sh --dry-run --jobs 24 --memory-gb 200 \
      --input-dir "$PWD/data" --report-dir "$HOME/aklt-replay/aklt-verification" --bwrap "$(which bwrap)"
    # inspect the dry run, then run it for real inside tmux, with /usr/bin/time -v, teeing to logs/20-cold-verify.txt

Notes:
- The authors used `--jobs 12 --memory-gb 160` on 64 threads. On 96 threads / 256 GB, `--jobs 24
  --memory-gb 200` is a reasonable start; reduce if the memory guard trips.
- Acceptance: the driver finishes, and `Audit` prints
  `'AKLTPalomar.aklt_gap' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Record: wall time, CPU-hours, peak memory, the count of generated modules (expected 7,964 + 5,032),
  and the hashes the driver reports; compare with `VERIFICATION.md`.

## 5. Level B: independent-kernel replay of the full proof (days; experimental)

Nobody has completed this. Follow `docs/INDEPENDENT-KERNELS.md` and `verification/feasibility/REL_FEAS.md.gz`.
1. Export the full unconditional `Solution` (not `Regression.Solution`) with the pinned `lean4export`;
   record size and hash. Watch disk and memory; this is the first place it can fail.
2. Run the Comparator configuration in `comparator.json` (fresh Lean replay + NanoDa) under bubblewrap.
3. Run con-ron on the same export.
4. For each: record wall time, CPU time, peak memory, and ACCEPT / REJECT / did-not-finish.
   A timeout is neither acceptance nor rejection; say so.
5. If the export is too large for the checkers, try the authors' "shift-encoding" experiment and
   record exactly what was changed.

Budget: up to 14 days. Check in daily and append to `logs/30-level-B.md`.

## 6. Reporting

Whatever the outcome, commit to `physics/aklt-square/replay/results/` in the research repository:
the hardware record, commit and checksum logs, the statement audit, timing tables for A and B, the
final axiom print, and a one-page summary stating plainly what was and was not verified.
Do not publish or contact the authors without the owner's go-ahead.
