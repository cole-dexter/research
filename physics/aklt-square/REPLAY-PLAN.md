# Independent verification of the square-lattice AKLT gap proof: plan and cost

Prepared 2026-12-01. Target: Aronow and Lopatto, *Uniform Spectral Gap for the AKLT Model on the Square
Lattice* (hexagonmath.org/2611.00580v1, 18 Nov 2026) and its Lean 4 formalisation
`github.com/pmaronow/aklt-lean`, tag `v1.0` (commit `375f0e0`, Lean `v4.35.0-rc2`).

All resource figures below are the authors' own measurements or planning estimates, taken from the
repository's `README.md`, `VERIFICATION.md` and `docs/INDEPENDENT-KERNELS.md`. We have not built anything yet.

## What "verification" can mean here

The proof has a hand-written part (checked in minutes) and two libraries of machine-generated
certificates: 7,964 modules ("H1") and 5,032 modules ("H3"). Three levels of checking are possible.

| Level | What it establishes | Authors' status |
|---|---|---|
| **A. Cold rebuild** | Every certificate and the final theorem are re-checked by Lean's kernel on a different machine, from the released numeric inputs. Confirms the result is reproducible and uses only the three standard axioms. | Done once, by the authors, on their own machine. |
| **B. Independent-kernel replay** | The whole proof, exported, is re-checked by kernels other than the one that compiled it (Lean's fresh replay via Comparator, NanoDa, con-ron). Removes trust in the compiling Lean process. | **Not done** for the full proof; done only for the closing module. The authors give estimates, not measurements. |
| **C. Statement audit** | A human-readable check that `Challenge.lean` (161 lines) really states the AKLT model and the gap. | Needs no hardware; can be done here. |

Level B is the one nobody has done and is the meaningful new contribution. Level A is its prerequisite.

## Resources

### Level A (cold rebuild)
- Authors' run: 64 hardware threads, 495 GiB RAM machine.
- H1: 152.5 CPU-hours, 4.4 h wall with 35 processes, peak aggregate memory 157 GB.
- H3: 23.2 CPU-hours, 1.8 h wall with 16 processes, peak aggregate memory 98 GB.
- Recommended driver flags: `--jobs 12 --memory-gb 160`.
- Disk: at least 100 GiB free for the runner guards; 150-200 GiB for the full workspace.
- **Requirement: 64 threads, 256 GB RAM, 300 GB fast disk. Expect 6-8 hours of computing; rent for 24 hours to allow set-up.**

### Level B (independent kernels) - authors' planning estimates
- Comparator's fresh Lean replay: 90-140 hours, **serial** (more cores do not help).
- NanoDa: 100-220 CPU-hours plus 4-6 hours of parsing.
- con-ron: 220-400 CPU-hours plus 4-6 hours of parsing.
- Export size: the H3 catalogues alone are about 36 GB of decimal digits; total unknown.
- Memory: unmeasured for the full export. Budget 256 GB minimum; 512 GB is safer.
- **Requirement: about the same machine, but for 7-14 days, with 500 GB-1 TB of disk. Single-thread speed matters more than core count.**
- **Risk:** the authors' own trial on a small H3 sample hit a 90-minute timeout in both independent
  checkers before finishing. The full replay may need engineering (their "shift-encoding" experiment)
  or may not complete. This is a genuine experiment, not a guaranteed run.

## Cost estimates

Prices are on-demand list prices found on 2026-12-01, mostly from third-party trackers; check the
provider's own calculator before ordering. Storage and data transfer add a few dollars.

| Provider and machine | vCPU / RAM | Price | Level A (24 h) | Level A+B (14 days) |
|---|---|---|---|---|
| **Hetzner** dedicated AX162-2 (EPYC 9454P, 2 x 1.92 TB NVMe) | 96 threads / 256 GB | EUR 842.30 per month or EUR 1.3498 per hour, plus one-off set-up EUR 419 (hetzner.com, 2026-12-01, excl. VAT) | about EUR 450 (24 h hourly + set-up) | **about EUR 870** (14 days hourly + set-up) |
| **Hetzner** cloud CCX63 (dedicated vCPU, 960 GB disk) | 48 / 192 GB | EUR 1.6138 per hour, capped at EUR 1,006.99 per month, no set-up fee | about EUR 39 | about EUR 540 |
| **OCI** VM.Standard.E5.Flex, 32 OCPU + 256 GB | 64 / 256 GB | about USD 1.5-1.9 per hour (sources disagree on the unit rates) | about USD 35-46 | about USD 500-650 |
| **AWS** m7i.16xlarge | 64 / 256 GB | USD 3.23 per hour | about USD 77 | about USD 1,080 |
| **AWS** r7i.16xlarge | 64 / 512 GB | USD 4.23 per hour | about USD 102 | about USD 1,420 |
| **Azure** E64s v5 | 64 / 512 GB | USD 4.03 per hour | about USD 97 | about USD 1,350 |
| **Google Cloud** n2-highmem-64 | 64 / 512 GB | USD 4.19 per hour | about USD 100 | about USD 1,410 |

Spot or preemptible pricing is 60-80% cheaper on AWS, Azure and Google, and is fine for Level A (it
resumes module by module). It is a poor fit for Level B, whose main step is one serial job of several
days.

## Recommendation

- **If the goal is Level A only:** OCI E5 Flex (cheapest hourly, immediate) or an AWS spot instance;
  about USD 40-100.
- **If the goal includes Level B (recommended, since it is the part nobody has done):** Hetzner.
  *Correction (2026-12-01, later):* the earlier figure of about EUR 199 per month for an "AX162-R"
  came from a 2024 press release and is wrong; that model is no longer listed. Live prices for the
  current AX162 line (EPYC 9454P, excl. VAT): AX162-1 128 GB / 2 x 3.84 TB, EUR 612.30 per month
  (set-up 304); AX162-2 256 GB / 2 x 1.92 TB, EUR 842.30 (set-up 419); the 512 GB AX162-3 and the
  256 GB + 2 x 15.36 TB AX162-4 cost EUR 1,597.30 and 1,797.30 (set-up 799 and 899; which is which
  not confirmed). All are also billed hourly.
  - Cheapest route: cloud CCX63 (48 vCPU, 192 GB, 960 GB), no set-up fee, created in minutes through
    the Cloud API. 192 GB is above the 157 GB measured peak of Level A but below the 256 GB budgeted
    for Level B, so Level B may not fit.
  - Safer route: AX162-2 (256 GB), ordered in Hetzner Robot; delivery can take hours to days.
- Budget ceiling to plan for: **about EUR 550 (CCX63, 14 days) to EUR 1,300 (AX162-2, one month
  plus set-up) on Hetzner, or USD 1,500 on a hyperscaler.**

## Run plan

1. Provision Ubuntu 24.04; install `elan`, Python 3.11+, PyYAML, GNU time, bubblewrap 0.12.0.
2. `git clone https://github.com/pmaronow/aklt-lean && git checkout v1.0`; download the release inputs
   (`h1-inputs.tar`, six H3 files) into `data/`.
3. Level C first (no compute): read `Challenge.lean` against the paper's definitions.
4. Level A: `bash scripts/cold-verify.sh --jobs 12 --memory-gb 160 --input-dir data --report-dir ../aklt-verification --bwrap $(which bwrap)`;
   confirm the final axiom print shows only `propext`, `Classical.choice`, `Quot.sound`.
5. Level B: export the full `Solution` with `lean4export`; run Comparator (fresh Lean replay + NanoDa)
   and con-ron on the export; record wall time, memory, and accept/reject for each.
6. Publish the logs, hashes and a short report whatever the outcome.

## What the outcome would mean

- Level A passing: the result is reproducible outside the authors' machine.
- Level B passing: the first independent-kernel verification of a 38-year-old open problem's proof.
- Any failure: either an environment problem (to be isolated) or a genuine defect, which would be
  significant news in itself.
