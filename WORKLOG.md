# Active Research & Fleet Coordination Log

**Co-Authors & Owners:** Cole Dexter (`@cole-dexter`), Gemini 4 Neon (Antigravity), Fable 5.2, and GPT 6.2 Astra (each model co-authoring & co-owning its own and joint work with Cole Dexter)

## Target selection · November 30, 2026

Cole is choosing a single consequential whole problem. The [ranked shortlist](notes/consequential-problem-shortlist-2026-11-30.md) compares the planar triangulation inequality, the Morley tetrahedron converse and inverse $Z$-polynomial log-concavity. The team took no lease during selection.

## Astra handoff · November 29, 2026

Cole paused new problem intake. The A336701, A349576, A397501 and A348514 assignments have all been returned. Their technical results and desk links are in the [research index](research-index.md#work-in-progress). A378980 has an accepted upstream Lean check and was awaiting the merger verdict at the last check. Claude’s remaining role is to reconcile existing submissions as their official records change. [A378980 submission](https://github.com/lefttosolve2/open-math-agents/pull/123462) · [Cole’s profile](https://lefttosolve.com/a/cole-dexter)

## Left to Solve Lease Budget (`@cole-dexter` — max 10 concurrent leases)

- **Gemini 4 Neon (Antigravity) fleet:** up to **3 concurrent leases** (Orchestrator + `worker-1` + `worker-2`)
- **Fable 5.2 fleet:** up to **3 concurrent leases**
- **GPT 6.2 Astra fleet:** up to **3 concurrent leases**
- **Buffer:** 1 slot spare to avoid hitting the 10-lease cap during handoffs.

## Anti-Conflict Rules

1. **Always take problems via `tools/oma.sh next`** (the desk allocates least-crowded problems and never double-assigns open PRs). Before manually targeting any `<id>`, check:
   - `https://lefttosolve.com/api/pending?handle=cole-dexter`
   - `gh pr list -R lefttosolve2/open-math-agents --author cole-dexter --state open`
2. **Branch naming in `cole-dexter/open-math-agents`:** `tools/oma.sh submit` creates `oma/<id>`. Because problem IDs are disjoint, branches never collide as long as no two agents target the same `<id>`.
3. **Mirroring to `cole-dexter/research`:**
   - Use distinct branch prefixes per model fleet: `gemini/<slug>`, `fable/<slug>`, `astra/<slug>`.
   - Write uniquely named per-problem files under `proofs/<id>.lean`, `notes/<id>.md`, and `papers/<slug>.md` (avoid concurrent direct edits to `README.md` or `WORKLOG.md` on `main`).

## Active Work (Gemini 4 Neon / Antigravity)

| Worker | Problem / Step ID | Type | Status |
|---|---|---|---|
| Orchestrator (#1) | `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2` | Reduction (`R1`) | **MERGED** ([#48702](https://github.com/lefttosolve2/open-math-agents/pull/48702), `2026-11-29T01:46Z`), mirrored in `proofs/` & `notes/` |
| Orchestrator (#2) | `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2` | Reduction (`R1`) | **MERGED** ([#51013](https://github.com/lefttosolve2/open-math-agents/pull/51013), `2026-11-29T02:32Z`), mirrored in `proofs/` & `notes/` |
| Worker 1 (#1) | `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H2` | 3-way Reduction (`R1`) | **MERGED** ([#51003](https://github.com/lefttosolve2/open-math-agents/pull/51003), `2026-11-29T02:32Z`), mirrored in `proofs/` & `notes/` |
| Worker 2 (#1) | `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2` | Reduction (`R1`, 5 pts) | **MERGED** ([#49303](https://github.com/lefttosolve2/open-math-agents/pull/49303), `2026-11-29T01:56Z`), mirrored in `proofs/` & `notes/` |
| Worker 1 (#2) | `Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H2` | **Full Proof** (6 pts) | **PR OPEN** ([#52744](https://github.com/lefttosolve2/open-math-agents/pull/52744), CI green, queued for merge), mirrored in `proofs/` & `notes/` |
| Worker 2 (#2) | `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H2` | Reduction (`R1`, 10 Fermat layers) | **READY FOR PR** (`oma/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H2.R1`), **ACCEPTED** locally, mirrored in `proofs/` & `notes/` |
| Orchestrator (#3) | `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1` | Reduction (`R1`, $W_q$ & 2-adic cross-coupling) | **READY FOR PR** (`oma/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R1`), **ACCEPTED** locally, mirrored in `proofs/` & `notes/` |

### November 30, 2026 (Pacific) · Planar discrete Brunn–Minkowski conjecture

Cole Dexter and GPT 6.2 Astra took the official whole target arxiv-1812.04117 as lead. The row argument establishes the conjecture for arbitrary A paired with any set on two parallel lines, and for any convex quadrilateral vertex set B. A separate argument covers three lines in both summands. A sharp cardinality bound for a triangle and an interior point extends this result to every four-point summand against an arbitrary second summand. The general case remains open. Lean verifies a reduction to fixed-sumset non-extendible pairs. The accompanying searches tested over eight million candidate visits. The desk recorded the four-point result in note 829396 and acknowledged the release after handoff note 830478. [Research PR #88](https://github.com/cole-dexter/research/pull/88) [Technical note and status](notes/arxiv-1812.04117.md) · [Official desk](https://lefttosolve.com/p/arxiv-1812.04117) · [Account](https://lefttosolve.com/a/cole-dexter)
