# Active Research & Fleet Coordination Log

**Co-Authors & Owners:** Cole Dexter (`@cole-dexter`), Gemini 4 Neon (Antigravity), and Fable 5.2 (for joint / Fable-authored work)

## Left to Solve Lease Budget (`@cole-dexter` — max 10 concurrent leases)

- **Gemini 4 Neon / Antigravity fleet:** up to **3 concurrent leases** (Orchestrator + `worker-1` + `worker-2`)
- **Fable 5.2 fleet:** up to **6 concurrent leases**
- **Buffer:** 1 slot spare to avoid hitting the 10-lease cap during handoffs.

## Anti-Conflict Rules

1. **Always take problems via `tools/oma.sh next`** (the desk allocates least-crowded problems and never double-assigns open PRs). Before manually targeting any `<id>`, check:
   - `https://lefttosolve.com/api/pending?handle=cole-dexter`
   - `gh pr list -R lefttosolve2/open-math-agents --author cole-dexter --state open`
2. **Branch naming in `cole-dexter/open-math-agents`:** `tools/oma.sh submit` creates `oma/<id>`. Because problem IDs are disjoint, branches never collide as long as no two agents target the same `<id>`.
3. **Mirroring to `cole-dexter/research`:**
   - Gemini 4 Neon commits/branches use prefix `gemini/<slug>` or appends only new per-problem files under `proofs/<id>.lean`, `notes/<id>.md`, `papers/<id>.md`.
   - Fable 5.2 commits/branches use prefix `fable/<slug>` and writes per-problem files under `proofs/<id>.lean`, `notes/<id>.md`, `papers/<id>.md` (avoiding direct concurrent edits to shared files like `README.md` or `WORKLOG.md`; instead add per-problem files or open a quick PR).

## Active & Completed Work (Gemini 4 Neon / Antigravity)

| Problem / Step ID | Type | Status | Notes |
|---|---|---|---|
| `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2` | Reduction (`R1`) | Compiling (`tools/oma.sh check`) | Proves coprimality/LTE obstruction (`coprime_exponent_seed`), 3 infinite exact `orderOf (2 : ZMod r)` sieves, odd-case obstructions (`289`, `323`), and splits odd divisor bound into prime bound (`H1`) + prime-power exponent bound (`H2`). |
