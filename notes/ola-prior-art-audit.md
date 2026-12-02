# Exhaustive Prior-Art & Ongoing-Work Audit: Ordered Leaf Attachment (OLA)

**Audit date:** December 1, 2026  
**Databases & sources queried:** OpenAlex API, Semantic Scholar Graph API, EuropePMC / PubMed, arXiv full-text & e-print LaTeX sources, bioRxiv / EcoEvoRxiv, ResearchGate, Zenodo API, Google Scholar / Web, alphaXiv, and GitHub REST API (all author accounts, lab organizations, and AI/Lean open-problem trackers).

> [!IMPORTANT]
> **Verdict:** Across every indexed database, preprint server, author bibliography, slide deck, and GitHub repository through December 2026, there are **zero preprints, published solutions, or ongoing repositories** addressing:
> 1. **Richman–Zhang–Matsen IV Conjecture 5** ($\mathbb{E}[d_{\mathrm{OLA}}(T, T')] = O(\mathrm{ht}(T))$ for a random single rooted SPR move),
> 2. **Richman–Zhang–Matsen IV Section 3 Question 1** (expected number of negative entries in the OLA vector of a tree shape under a uniformly random leaf permutation and its relationship to tree balance), or
> 3. **Linz–St. John–Semple–Wicke Open Problem 2** (lowering the constant $c = 28$ in $d_{\mathrm{OLA}}^*(T, T') \le c \cdot d_{\mathrm{rSPR}}(T, T')$ and determining the sharp constant) and **Open Problem 3** (comparability among $d_{\mathrm{OLA}}^*, d_{\mathrm{PV}}^*, d_{\mathrm{HOP}}^*$).
>
> Crucially, reading the full LaTeX sources of all citing papers revealed that **two other** informal Discussion bullets from Richman et al. (leaf-shuffling sensitivity and multifurcating extensions) *were* addressed in late 2025 / March 2026 — we explicitly separate and credit those below so there is zero overlap.

---

## 1. Primary Source Papers Audited in Full (LaTeX Source Level)

1. **D. H. Richman, C. Zhang, & F. A. Matsen IV**, *"Vector Encoding of Phylogenetic Trees by Ordered Leaf Attachment"*, *Bulletin of Mathematical Biology* **88**(4):58 (published March 18, 2026; `doi:10.1007/s11538-026-01611-9`; `arXiv:2503.10169v2`; PubMed `41848929`).
2. **S. Linz, K. St. John, C. Semple, & K. Wicke**, *"Order-Dependent dissimilarity measures on phylogenetic trees"*, *Journal of Mathematical Biology* **92**(4):53 (published March 17, 2026; `doi:10.1007/s00285-026-02373-7`; `arXiv:2507.11254`; PubMed `41843176`).

---

## 2. Complete Citation Audit (Every Citing Work Across All Databases)

Combining OpenAlex (`W4408866468` / `10.1007/s11538-026-01611-9` and `W4412403437` / `10.1007/s00285-026-02373-7`), Semantic Scholar, PubMed/EuropePMC, arXiv, and Zenodo yields **6 unique citing works** for Richman et al. (2026) and **3 unique citing works** for Linz et al. (2026) (a strict subset). Every single one has been inspected:

| # | Citing Paper / Preprint | Venue / ID | Exact Overlap Check |
| :--- | :--- | :--- | :--- |
| 1 | **Linz, St. John, Semple, & Wicke** (March 17, 2026), *Order-Dependent dissimilarity measures on phylogenetic trees* | *J. Math. Biol.* 92:53 (`arXiv:2507.11254`) | **Read full LaTeX source.** Solves Richman et al. *Discussion Bullet 2* (proving $\|d_{\mathrm{OLA}}^\sigma(T,T') - d_{\mathrm{OLA}}^{\sigma'}(T,T')\| \le n-2$ is sharp, Section 3.1), proves $d_{\mathrm{OLA}}^*(T,T') \le 28\,d_{\mathrm{rSPR}}(T,T')$ (Theorem 3.3), and **poses Open Problems 1–3**. Does **not** touch Richman et al. Conjecture 5 or Discussion Bullet 1 (negative entries / tree balance). |
| 2 | **Markin & Anderson** (Sept 19, 2025), *Ordered Leaf Attachment (OLA) Vectors can Identify Reticulation Events even in Multifurcated Trees* | `arXiv:2509.16405` | **Read full 508-line LaTeX source.** Defines a modified *"corrected OLA distance"* $\hat{d}_\sigma$ matching the MAAF reticulation number and resolves Richman et al. *Discussion Bullet 3* (multifurcating trees). Explicitly notes in Section 7 that minimizing standard Hamming OLA distance $d_\sigma$ over $\sigma$ remains open. Zero overlap with Conjecture 5, Discussion Bullet 1, or Linz et al. Open Problems 2–3. |
| 3 | **Scheidwasser et al.** (2025), *phylo2vec: a Library for Vector-based Phylogenetic Tree Manipulation* | *JOSS* (`10.21105/joss.09040`, `arXiv:2506.19490`) | Software library paper for Phylo2Vec; cites Richman et al. only in introductory related work. |
| 4 | **Moulton & Spillner** (2026), *Labeling and Folding Multi-Labeled Trees* | *Electron. J. Combin.* 33(3):#P3.88 (`arXiv:2510.20292`) | Generalizes Erdős–Székely multiset partitions to multi-labeled trees and labelable networks; cites Richman et al. and Linz et al. only as motivating tree-encoding background. |
| 5 | **Eremeev, Said, & Borovitskiy** (April 15, 2026), *Heat and Matérn Kernels on Matchings* | `arXiv:2604.14331` (`cs.LG`) | Constructs zonal-polynomial kernels on perfect matchings (via Diaconis–Holmes bijection); background citation only. |
| 6 | **Baron, Amin, & Wilson** (Oct 13, 2026), *Deep Generative Models for Phylogenetic Inference with Complex Evolutionary Processes* | `arXiv:2610.19053` (`cs.LG`) | Discrete-diffusion GNNs for simulation-based posterior tree sampling; background citation only. |

- **Zenodo API** (`"ordered leaf attachment"`, `2503.10169`, `2507.11254`): **0 hits**.
- **Linz et al. (2026) post-publication citations:** **0 follow-up papers or preprints** after March 17, 2026.

---

## 3. Author GitHub, Homepage, & Slide-Deck Audit (All 7 Authors)

| Author | Sources Checked | Findings Through Late 2026 |
| :--- | :--- | :--- |
| **David Harry Richman** (NYCU) | GitHub `harryrichman` (all repos & commits), `harryrichman.github.io` (updated Sept 2026, including all 2026 slide decks through June 2026), NYCU faculty page (updated Aug 12, 2026) | Inspected his two 2026-updated repos: `harryrichman/tree-distance` (updated Oct 28, 2026 — confirmed via `README.md` and `tree-distance.tex` to be `arXiv:2411.11488`, *Minors of tree distance matrices* generalizing Graham–Pollak with Shokrieh & Wu, unrelated to OLA) and `harryrichman/tree-shape-rank-app` (JS app for Colijn–Plazzotta metric). His 2026 talks/preprints are on resistance matrices (`arXiv:2606.21902`), Lean matrix-tree theorem, tropical Weierstrass weights, and cophenetic $p$-adic valuations. **Zero ongoing OLA work.** |
| **Cheng Zhang** (Peking Univ.) | GitHub `zcrabbit` (`zcrabbit.github.io/pages/publications.md`, `vbpi-gnn` updated Nov 22, 2026, `PhyloInfer`) | All 2025–2026 work is on variational discrete diffusion (`ICLR 2026`) and GNN Bayesian inference. **Zero OLA follow-ups.** |
| **Frederick A. Matsen IV** (Fred Hutch) | GitHub `matsengrp/ola-encoding` (cloned & inspected in full) and `matsengrp` org repos | `matsengrp/ola-encoding` has **0 issues, 0 PRs, 0 forks, 1 branch (`main`)**, last push Oct 21, 2025. Only other 2026 tree-search work with Richman is `bioRxiv:10.64898/2026.01.14.699358` (*Systematic Biology* `syag062`, RNN parsimony edge prediction, not OLA theory). |
| **Simone Linz** (Univ. of Auckland) | `simonelinz.wordpress.com` (updated July 2026), DBLP / OpenAlex / Scholar | 2026 works are *What Is… Phylogenetics?* (*AMS Notices* Feb 2026, with Wicke) and LGT identifiability (`arXiv:2607.14653`, with Kubatko & Wicke). Also checked Kelk, Linz, & Meuwese (`arXiv:2202.09904`, `9k-3` rSPR kernel): crucially, that kernel uses the *3-2-chain reduction* which decrements $d_{\mathrm{rSPR}}$ by $1$, explaining why Linz herself could only invoke Bordewich–Semple's classical $28\,d_{\mathrm{rSPR}}$ subtree+chain kernel in `2507.11254` and posed Open Problem 2 ($c \lt 28$). |
| **Kristina Wicke** (NJIT) | `kristinawicke.wordpress.com/publications/`, GitHub `kristinawicke/kristinawicke.github.io/_bibliography/papers.bib` (updated Sept 20, 2026), alphaXiv | Complete 2026–2027 publication & submitted-preprint list verified (`2601.15219` $B_1$ balance, `2607.12778` agreement subtrees, `2607.14653` LGT, `2607.22097` monophyly, `2608.15278` biodiversity chapter). **Zero OLA follow-ups.** |
| **Katherine St. John** (Hunter / AMNH) & **Charles Semple** (Canterbury) | alphaXiv `@katherine-st-john`, ResearchGate, OpenAlex | No post-March-2026 preprints on OLA or vector dissimilarities. |

---

## 4. Open-Problem, AI-Math, & Lean Formalization Trackers Checked

- **`facebookresearch/atlas-lean`:** Contains roadmap stubs only for *already-proved* results in Richman et al. (Theorem 1 bijection, Theorem 3 NNI $\le 4$) and Linz et al. (proved $28\,d_{\mathrm{rSPR}}$ and HOP = hybrid number theorems) — **zero** entries or proofs for Conjecture 5, negative-entry expectation, or Open Problem 2 ($c \lt 28$).
- **`vltanh/phylogenetics-open-questions`:** Inspected full `questions/` and `literature/` JSON catalog — **0 entries** on OLA (`2503.10169` or `2507.11254`).
- **`alectionary/vibe-math`:** Inspected `state.json` and `answered.json` — **0 entries** on OLA.
- **`cole-dexter/open-math-agents` & `cole-dexter/research`:** Confirmed **0 entries** on phylogenetics or OLA.

---

## 5. Clean, Untouched Research Scope Ready to Attack

| Sub-Problem | Exact Statement | Status After Audit |
| :--- | :--- | :--- |
| **A. Richman–Zhang–Matsen IV Conjecture 5** | Bound $\mathbb{E}[d_{\mathrm{OLA}}(T, T')]$ in terms of $\mathrm{ht}(T)$ for a single random rooted SPR move $T'$ from any $T \in \widehat{\mathcal{RBT}}_n$ (analyzing uniform `(prune, regraft)` moves, uniform distinct rSPR-neighbor topologies, and the authors' two-stage sampler in `ola/tree_rearrangement.py`). | **100% open & untouched** |
| **B. Richman–Zhang–Matsen IV Section 3 Question 1** | Determine the exact expected number of negative entries in the OLA vector of any tree shape $T$ under a uniformly random leaf permutation $\sigma \in S_n$, and prove its exact relationship to tree balance / clade sizes / cherries. | **100% open & untouched** |
| **C. Linz–St. John–Semple–Wicke Open Problem 2** | Improve the upper bound $d_{\mathrm{OLA}}^*(T, T') \le 28 \cdot d_{\mathrm{rSPR}}(T, T')$ to a sharp constant $c^* \lt 28$ (with matching extremal tree families). | **100% open & untouched** |
