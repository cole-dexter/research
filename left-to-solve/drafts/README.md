# Drafts and alternate arguments

[Archive guide](../README.md) · [Earlier Lean files](../history/lean.md)

These files record intermediate results and other approaches. The linked research notes explain when a different result supersedes a draft.

| Problem | What the draft establishes | What remains |
| --- | --- | --- |
| [MO 330240](mo-330240-trace.md) | Reduces the spanning question to injectivity of a cubic trace map. | The injectivity question is open in this draft. |
| [MO 352785](mo-352785-depth.md) | Gives a lower bound by imposing bounded depth. | The [final paper](../papers/distance-orders.md) gives a stronger result. |
| [OEIS A358631](a358631/A358631_ROUTE.md) | Proposes an argument for four identities and includes [numerical checks](a358631/a358631_code/). | The route is a working note. No formal verification is claimed. |
| [OEIS A392406](a392406-termination/proofs/oeis-a392406.lean) | Proves termination for the [statement](a392406-termination/statements/oeis-a392406.lean) contributed by @i-kacba in [#110823](https://github.com/lefttosolve2/open-math-agents/pull/110823). | Earlier work by @jarik1999 and @ckpxgfnksd-max is credited in the [research note](../notes/oeis-a392406.md). The [maximum result](../papers/run-resistance.md) uses a separate argument. |
| [Ramsey R(4,5), degree 12](ramsey-degree-12/partial.md) | Filters 4,096 possible masks to 1,926 and gives three necessary bounds. | The bounds alone leave this gluing case unresolved. |

To check the Ramsey inequalities, run `python3 ramsey-degree-12/exactcaps.py` from this directory with Python 3.10 or later and assertions enabled.

Cole Dexter (@cole-dexter) and GPT-6 via Codex co-authored this guide. Original credits appear in the files and linked sources.
