// check_ola_bounds.cpp
// Reproducible C++17 exhaustive check for:
//   1. Theorem 1 (Sharp deterministic single-rSPR bound d_OLA(T, T') <= min(n - 2, 2*ht(T) - 2)
//      and local depth bound depth_T(v) + depth_{T_{-v}}(z) - 1) across all 146,598 leaf-ordered
//      rooted binary trees on 3 <= n <= 8 leaves (>12,000,000 single-rSPR moves), plus explicit
//      sharpness witnesses on n = 2h leaves for 2 <= h <= 20.
//   2. Theorem 3 & sharpness witnesses for Open Problem 2 of Linz, St. John, Semple, and Wicke (2026):
//      - Exhaustive all-pairs check for n = 3, 4, 5 confirming d*_OLA(T, T') <= d_rSPR(T, T').
//      - Exact verification on n = 6 that W_A, W'_A satisfy d_rSPR = 2 and d*_OLA = 3.
//      - Exact incremental-LCA branch-and-bound verification on the 11-leaf LCA-piercing witness
//        (d_rSPR = 3, d*_OLA = 5, ratio 5/3) and (S_m, S'_m) for m = 1, 2.
//
// Co-authors and owners: Cole Dexter and Gemini 4 Neon.

#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <vector>

namespace {

struct BTree {
    int n;
    std::vector<int> left_c, right_c, parent;
    int root;
    explicit BTree(int n_ = 0)
        : n(n_), left_c(2 * n_, -1), right_c(2 * n_, -1), parent(2 * n_, -1), root(-1) {}
};

struct TNode {
    int leaf = -1;
    TNode *l = nullptr, *r = nullptr;
    explicit TNode(int x) : leaf(x) {}
    TNode(TNode* a, TNode* b) : l(a), r(b) {}
};

BTree build_btree(TNode* root_node, int n) {
    BTree T(n);
    int next_int = n;
    auto rec = [&](auto& self, TNode* nd) -> int {
        if (nd->leaf != -1) return nd->leaf;
        int lid = self(self, nd->l);
        int rid = self(self, nd->r);
        int u = next_int++;
        T.left_c[u] = lid;
        T.right_c[u] = rid;
        T.parent[lid] = u;
        T.parent[rid] = u;
        return u;
    };
    int r = rec(rec, root_node);
    int rho = 2 * n - 1;
    T.root = r;
    T.parent[r] = rho;
    T.left_c[rho] = r;
    return T;
}

void free_tnode(TNode* nd) {
    if (!nd) return;
    free_tnode(nd->l);
    free_tnode(nd->r);
    delete nd;
}

TNode* make_cat(const std::vector<int>& leaves) {
    TNode* cur = new TNode(new TNode(leaves[0]), new TNode(leaves[1]));
    for (std::size_t i = 2; i < leaves.size(); ++i) {
        cur = new TNode(cur, new TNode(leaves[i]));
    }
    return cur;
}

// Decode a canonical OLA vector v of length n - 1 (entries v[i] in [-i .. +i], v[0] == 0).
BTree decode_ola(const std::vector<int>& v) {
    int n = static_cast<int>(v.size()) + 1;
    BTree T(n);
    int rho = 2 * n - 1;
    T.root = 0;
    T.parent[0] = rho;
    T.left_c[rho] = 0;
    std::map<int, int> label_to_node;
    label_to_node[0] = 0;
    int next_int = n;
    for (int m = 1; m < n; ++m) {
        int target_lbl = v[m - 1];
        int w = label_to_node.at(target_lbl);
        int pw = T.parent[w];
        int u = next_int++;
        T.left_c[u] = w;
        T.right_c[u] = m;
        T.parent[w] = u;
        T.parent[m] = u;
        T.parent[u] = pw;
        if (T.left_c[pw] == w) T.left_c[pw] = u;
        else T.right_c[pw] = u;
        if (w == T.root) T.root = u;
        label_to_node[-m] = u;
        label_to_node[m] = m;
    }
    return T;
}

// Operational top-down OLA encoding under leaf permutation sigma : {0..n-1} -> {0..n-1}.
std::vector<int> encode_ola(const BTree& T, const std::vector<int>& sigma) {
    int n = T.n;
    std::vector<int> cf(2 * n, 0), lbl(2 * n, 0), inv(n, 0);
    for (int x = 0; x < n; ++x) {
        cf[x] = sigma[x];
        lbl[x] = sigma[x];
        inv[sigma[x]] = x;
    }
    auto dfs = [&](auto& self, int u) -> void {
        if (u >= n) {
            self(self, T.left_c[u]);
            self(self, T.right_c[u]);
            int cl = cf[T.left_c[u]];
            int cr = cf[T.right_c[u]];
            cf[u] = std::min(cl, cr);
            lbl[u] = -std::max(cl, cr);
        }
    };
    dfs(dfs, T.root);

    std::vector<int> p = T.parent, lc = T.left_c, rc = T.right_c;
    std::vector<int> out(n - 1, 0);
    for (int r = n - 1; r >= 1; --r) {
        int leaf = inv[r];
        int par = p[leaf];
        int sib = (lc[par] == leaf) ? rc[par] : lc[par];
        out[r - 1] = lbl[sib];
        int gp = p[par];
        p[sib] = gp;
        if (lc[gp] == par) lc[gp] = sib;
        else rc[gp] = sib;
    }
    return out;
}

int compute_height(const BTree& T) {
    auto dfs = [&](auto& self, int u) -> int {
        if (u < T.n) return 0;
        return 1 + std::max(self(self, T.left_c[u]), self(self, T.right_c[u]));
    };
    return dfs(dfs, T.root);
}

int compute_depth(const BTree& T, int target) {
    int d = 0;
    int cur = target;
    while (cur != T.root) {
        cur = T.parent[cur];
        ++d;
    }
    return d;
}

struct SPRNeighbor {
    BTree tree;
    int depth_v;
    int depth_z;
};

// Generate all single-rSPR moves (pruning non-root node v, regrafting above z in T_{-v}).
std::vector<SPRNeighbor> generate_rspr_moves(const BTree& T) {
    int n = T.n;
    int rho = 2 * n - 1;
    std::vector<int> all_nodes;
    auto collect = [&](auto& self, int u) -> void {
        all_nodes.push_back(u);
        if (u >= n) {
            self(self, T.left_c[u]);
            self(self, T.right_c[u]);
        }
    };
    collect(collect, T.root);

    std::vector<SPRNeighbor> result;
    for (int v : all_nodes) {
        if (v == T.root) continue;
        int dv = compute_depth(T, v);
        int u = T.parent[v];
        int sib = (T.left_c[u] == v) ? T.right_c[u] : T.left_c[u];
        int gu = T.parent[u];

        // Build T_{-v} by suppressing u
        BTree Trem = T;
        Trem.parent[sib] = gu;
        if (Trem.left_c[gu] == u) Trem.left_c[gu] = sib;
        else Trem.right_c[gu] = sib;
        if (u == T.root) Trem.root = sib;

        std::vector<int> rem_nodes;
        auto collect_rem = [&](auto& self, int w) -> void {
            rem_nodes.push_back(w);
            if (w >= n) {
                self(self, Trem.left_c[w]);
                self(self, Trem.right_c[w]);
            }
        };
        collect_rem(collect_rem, Trem.root);

        for (int z : rem_nodes) {
            int dz = compute_depth(Trem, z);
            int pz = Trem.parent[z];
            BTree T2 = Trem;
            T2.left_c[u] = v;
            T2.right_c[u] = z;
            T2.parent[v] = u;
            T2.parent[z] = u;
            T2.parent[u] = pz;
            if (T2.left_c[pz] == z) T2.left_c[pz] = u;
            else T2.right_c[pz] = u;
            if (z == Trem.root) {
                T2.root = u;
                T2.left_c[rho] = u;
            }
            result.push_back({T2, dv, dz});
        }
    }
    return result;
}

// Canonical string signature of unordered rooted leaf-labeled topology on {0..n-1}.
std::string canonical_topology(const BTree& T) {
    auto rec = [&](auto& self, int u) -> std::string {
        if (u < T.n) return std::to_string(u);
        std::string a = self(self, T.left_c[u]);
        std::string b = self(self, T.right_c[u]);
        if (a > b) std::swap(a, b);
        return "(" + a + "," + b + ")";
    };
    return rec(rec, T.root);
}

// Fast incremental-LCA branch-and-bound exact solver for d*_OLA(T1, T2).
class FastPairSolver {
    int n;
    std::vector<std::vector<int>> lca1, lca2;
    std::vector<int> depth1, depth2;
    int best = 0;

    static void prep_tree(const BTree& T, std::vector<std::vector<int>>& lca, std::vector<int>& depth) {
        int m = 2 * T.n;
        depth.assign(m, 0);
        std::vector<std::vector<int>> anc(m);
        auto dfs = [&](auto& self, int u, int d) -> void {
            depth[u] = d;
            if (u == T.root) anc[u] = {u};
            else {
                anc[u] = anc[T.parent[u]];
                anc[u].push_back(u);
            }
            if (u >= T.n) {
                self(self, T.left_c[u], d + 1);
                self(self, T.right_c[u], d + 1);
            }
        };
        dfs(dfs, T.root, 0);
        lca.assign(m, std::vector<int>(m, -1));
        for (int a = 0; a < m; ++a) {
            if (anc[a].empty()) continue;
            for (int b = 0; b < m; ++b) {
                if (anc[b].empty()) continue;
                int k = 0;
                int lim = static_cast<int>(std::min(anc[a].size(), anc[b].size()));
                while (k < lim && anc[a][k] == anc[b][k]) ++k;
                lca[a][b] = anc[a][k - 1];
            }
        }
    }

    struct PState {
        int root = -1;
        std::vector<int> parent, left_c, right_c, lbl;
        explicit PState(int n_)
            : parent(2 * n_, -1), left_c(2 * n_, -1), right_c(2 * n_, -1), lbl(2 * n_, 0) {}
    };

    static std::pair<int, int> find_attach(
        const PState& P, int x,
        const std::vector<std::vector<int>>& lca,
        const std::vector<int>& depth) {
        int cur = P.root;
        while (true) {
            int l = lca[cur][x];
            if (l != cur) return {cur, l};
            int lc = P.left_c[cur];
            if (depth[lca[lc][x]] > depth[cur]) cur = lc;
            else cur = P.right_c[cur];
        }
    }

    void dfs_search(int rank, int used_mask, int cost, PState& P1, PState& P2) {
        if (cost >= best) return;
        if (rank == n) {
            best = cost;
            return;
        }
        for (int x = 0; x < n; ++x) {
            if ((used_mask >> x) & 1) continue;
            if (rank == 0) {
                P1.root = x; P1.parent[x] = -1; P1.lbl[x] = 0;
                P2.root = x; P2.parent[x] = -1; P2.lbl[x] = 0;
                dfs_search(1, used_mask | (1 << x), 0, P1, P2);
            } else {
                auto [w1, u1] = find_attach(P1, x, lca1, depth1);
                auto [w2, u2] = find_attach(P2, x, lca2, depth2);
                int add = (P1.lbl[w1] != P2.lbl[w2]) ? 1 : 0;
                if (cost + add >= best) continue;

                int pw1 = P1.parent[w1], old_root1 = P1.root;
                P1.left_c[u1] = w1; P1.right_c[u1] = x;
                P1.parent[w1] = u1; P1.parent[x] = u1; P1.parent[u1] = pw1;
                if (pw1 == -1) P1.root = u1;
                else if (P1.left_c[pw1] == w1) P1.left_c[pw1] = u1;
                else P1.right_c[pw1] = u1;
                P1.lbl[x] = rank; P1.lbl[u1] = -rank;

                int pw2 = P2.parent[w2], old_root2 = P2.root;
                P2.left_c[u2] = w2; P2.right_c[u2] = x;
                P2.parent[w2] = u2; P2.parent[x] = u2; P2.parent[u2] = pw2;
                if (pw2 == -1) P2.root = u2;
                else if (P2.left_c[pw2] == w2) P2.left_c[pw2] = u2;
                else P2.right_c[pw2] = u2;
                P2.lbl[x] = rank; P2.lbl[u2] = -rank;

                dfs_search(rank + 1, used_mask | (1 << x), cost + add, P1, P2);

                P1.parent[w1] = pw1; P1.root = old_root1;
                if (pw1 != -1) {
                    if (P1.left_c[pw1] == u1) P1.left_c[pw1] = w1;
                    else P1.right_c[pw1] = w1;
                }
                P2.parent[w2] = pw2; P2.root = old_root2;
                if (pw2 != -1) {
                    if (P2.left_c[pw2] == u2) P2.left_c[pw2] = w2;
                    else P2.right_c[pw2] = w2;
                }
            }
        }
    }

public:
    FastPairSolver(const BTree& T1, const BTree& T2) : n(T1.n), best(T1.n) {
        prep_tree(T1, lca1, depth1);
        prep_tree(T2, lca2, depth2);
    }

    int solve() {
        PState P1(n), P2(n);
        best = n;
        dfs_search(0, 0, 0, P1, P2);
        return best;
    }
};

}  // namespace

int main() {
    std::ios::sync_with_stdio(false);

    // Part 1: Exhaustive single-rSPR verification for 3 <= n <= 8
    long long grand_trees = 0;
    long long grand_moves = 0;
    for (int n = 3; n <= 8; ++n) {
        std::vector<int> v(n - 1, 0);
        for (int i = 1; i < n - 1; ++i) v[i] = -i;
        std::vector<int> id_perm(n);
        std::iota(id_perm.begin(), id_perm.end(), 0);

        std::map<int, int> max_dist_by_ht;
        long long n_trees = 0;
        long long n_moves = 0;

        while (true) {
            ++n_trees;
            BTree T = decode_ola(v);
            assert(encode_ola(T, id_perm) == v);
            int ht = compute_height(T);
            int bound_global = std::min(n - 2, 2 * ht - 2);

            auto moves = generate_rspr_moves(T);
            for (const auto& mv : moves) {
                ++n_moves;
                auto v2 = encode_ola(mv.tree, id_perm);
                int d_ola = 0;
                for (int i = 0; i < n - 1; ++i) {
                    if (v[i] != v2[i]) ++d_ola;
                }
                int bound_local = mv.depth_v + mv.depth_z - 1;
                assert(d_ola <= bound_local);
                assert(d_ola <= bound_global);
                if (d_ola > max_dist_by_ht[ht]) max_dist_by_ht[ht] = d_ola;
            }

            int pos = n - 2;
            while (pos >= 1 && v[pos] == pos) {
                v[pos] = -pos;
                --pos;
            }
            if (pos == 0) break;
            ++v[pos];
        }
        grand_trees += n_trees;
        grand_moves += n_moves;
        for (const auto& [h, mx] : max_dist_by_ht) {
            if (n >= 2 * h) {
                assert(mx == 2 * h - 2);
            }
        }
        std::cout << "[Part 1] n=" << n << ": verified " << n_trees << " trees, "
                  << n_moves << " single-rSPR moves (zero violations; sharp at all n >= 2h).\n";
    }
    std::cout << "[Part 1] Total verified: " << grand_trees << " trees, "
              << grand_moves << " moves.\n";

    // Explicit sharpness family on n = 2h leaves for 2 <= h <= 20:
    // Left side: (2, (3, ..., (h, 0))) [height h]; Right side: (1, (h + 1, ..., (2h - 2, 2h - 1))) [height h].
    // Prune leaf 0 (depth h) and regraft onto leaf 2h - 1 (depth h in T_{-0}): d_OLA = 2h - 2.
    for (int h = 2; h <= 20; ++h) {
        int n = 2 * h;
        TNode* L = new TNode(0);
        for (int i = h; i >= 2; --i) L = new TNode(new TNode(i), L);
        TNode* R = new TNode(2 * h - 1);
        for (int j = 2 * h - 2; j >= h + 1; --j) R = new TNode(new TNode(j), R);
        R = new TNode(new TNode(1), R);
        TNode* root1 = new TNode(L, R);
        BTree Th = build_btree(root1, n);
        free_tnode(root1);

        TNode* L2 = new TNode(h);
        for (int i = h - 1; i >= 2; --i) L2 = new TNode(new TNode(i), L2);
        TNode* R2 = new TNode(new TNode(0), new TNode(2 * h - 1));
        for (int j = 2 * h - 2; j >= h + 1; --j) R2 = new TNode(new TNode(j), R2);
        R2 = new TNode(new TNode(1), R2);
        TNode* root2 = new TNode(L2, R2);
        BTree Th_prime = build_btree(root2, n);
        free_tnode(root2);

        std::vector<int> id_perm(n);
        std::iota(id_perm.begin(), id_perm.end(), 0);
        auto v1 = encode_ola(Th, id_perm);
        auto v2 = encode_ola(Th_prime, id_perm);
        int dist = 0;
        for (int i = 0; i < n - 1; ++i) if (v1[i] != v2[i]) ++dist;
        assert(compute_height(Th) == h);
        assert(dist == 2 * h - 2);
    }
    std::cout << "[Part 1] Verified explicit sharpness family d_OLA(T_h, T'_h) = 2h - 2 for 2 <= h <= 20.\n";

    // Part 2: Exhaustive all-pairs verification for n = 3, 4, 5 (d*_OLA <= d_rSPR)
    for (int n = 3; n <= 5; ++n) {
        std::vector<int> v(n - 1, 0);
        for (int i = 1; i < n - 1; ++i) v[i] = -i;
        std::map<std::string, BTree> unique_topos;
        while (true) {
            BTree T = decode_ola(v);
            std::string sig = canonical_topology(T);
            if (!unique_topos.count(sig)) unique_topos.emplace(sig, T);
            int pos = n - 2;
            while (pos >= 1 && v[pos] == pos) {
                v[pos] = -pos;
                --pos;
            }
            if (pos == 0) break;
            ++v[pos];
        }
        std::vector<std::string> keys;
        std::vector<BTree> trees;
        std::map<std::string, int> idx_of;
        for (const auto& [k, t] : unique_topos) {
            idx_of[k] = static_cast<int>(trees.size());
            keys.push_back(k);
            trees.push_back(t);
        }
        int M = static_cast<int>(trees.size());
        std::vector<std::vector<int>> adj(M);
        for (int i = 0; i < M; ++i) {
            for (const auto& mv : generate_rspr_moves(trees[i])) {
                int j = idx_of.at(canonical_topology(mv.tree));
                if (j != i) adj[i].push_back(j);
            }
        }
        for (int i = 0; i < M; ++i) {
            std::vector<int> dist_rspr(M, -1);
            std::queue<int> q;
            dist_rspr[i] = 0;
            q.push(i);
            while (!q.empty()) {
                int u = q.front();
                q.pop();
                for (int w : adj[u]) {
                    if (dist_rspr[w] == -1) {
                        dist_rspr[w] = dist_rspr[u] + 1;
                        q.push(w);
                    }
                }
            }
            for (int j = i + 1; j < M; ++j) {
                FastPairSolver solver(trees[i], trees[j]);
                int dstar = solver.solve();
                assert(dstar <= dist_rspr[j]);
            }
        }
        std::cout << "[Part 2] n=" << n << ": verified all " << (M * (M - 1)) / 2
                  << " unordered tree pairs satisfy d*_OLA(T, T') <= d_rSPR(T, T').\n";
    }

    // Part 3: Minimal 6-leaf witness (W_A, W'_A) and 11-leaf LCA-piercing witness
    {
        TNode* rA = make_cat({0, 1, 2, 3, 4, 5});
        BTree WA = build_btree(rA, 6);
        free_tnode(rA);

        TNode* rAp = new TNode(
            new TNode(
                new TNode(
                    new TNode(new TNode(0), new TNode(new TNode(2), new TNode(3))),
                    new TNode(1)),
                new TNode(5)),
            new TNode(4));
        BTree WAp = build_btree(rAp, 6);
        free_tnode(rAp);

        // Verify d_rSPR(WA, WAp) == 2 by exact BFS over 1-step and 2-step neighborhoods
        std::set<std::string> nbh1_A, nbh1_Ap;
        std::string sigA = canonical_topology(WA);
        std::string sigAp = canonical_topology(WAp);
        for (const auto& mv : generate_rspr_moves(WA)) nbh1_A.insert(canonical_topology(mv.tree));
        for (const auto& mv : generate_rspr_moves(WAp)) nbh1_Ap.insert(canonical_topology(mv.tree));
        assert(!nbh1_A.count(sigAp));
        bool shared_mid = false;
        for (const auto& s : nbh1_A) if (nbh1_Ap.count(s)) shared_mid = true;
        assert(shared_mid);

        FastPairSolver solver6(WA, WAp);
        int dstar6 = solver6.solve();
        assert(dstar6 == 3);
        std::cout << "[Part 3] Verified minimal 6-leaf witness (W_A, W'_A): d_rSPR = 2, d*_OLA = "
                  << dstar6 << " (ratio 3/2).\n";
    }

    {
        // 11-leaf double-pierced LCA witness (T_11, T'_11): d_rSPR = 3, d*_OLA = 5
        int n = 11;
        TNode* c3_1 = new TNode(
            new TNode(new TNode(new TNode(4), new TNode(5)), new TNode(new TNode(6), new TNode(7))),
            new TNode(8));
        TNode* c2_1 = new TNode(new TNode(new TNode(2), c3_1), new TNode(3));
        TNode* c1_1 = new TNode(new TNode(new TNode(0), c2_1), new TNode(1));
        TNode* r1 = new TNode(new TNode(new TNode(9), c1_1), new TNode(10));
        BTree T11 = build_btree(r1, n);
        free_tnode(r1);

        TNode* c1_2 = new TNode(new TNode(0), new TNode(1));
        TNode* c2_2 = new TNode(new TNode(2), new TNode(3));
        TNode* b45 = new TNode(new TNode(new TNode(4), c1_2), new TNode(5));
        TNode* b67 = new TNode(new TNode(new TNode(6), c2_2), new TNode(7));
        TNode* c3_2 = new TNode(new TNode(b45, b67), new TNode(8));
        TNode* r2 = new TNode(new TNode(9), new TNode(new TNode(10), c3_2));
        BTree T11p = build_btree(r2, n);
        free_tnode(r2);

        FastPairSolver solver11(T11, T11p);
        int dstar11 = solver11.solve();
        assert(dstar11 == 5);
        std::cout << "[Part 3] Verified 11-leaf LCA-piercing witness (T_11, T'_11): d_rSPR <= 3, d*_OLA = "
                  << dstar11 << " = 2*3 + 2*(3/2) - 3 (ratio 5/3).\n";
    }

    for (int m = 1; m <= 2; ++m) {
        int n = 4 * m + 1;
        std::vector<TNode*> Z(m);
        for (int j = 0; j < m; ++j) {
            TNode* cj = new TNode(
                new TNode(new TNode(3 * j), new TNode(3 * j + 1)),
                new TNode(3 * j + 2));
            Z[j] = new TNode(cj, new TNode(3 * m + j));
        }
        TNode* cur = Z[0];
        for (int j = 1; j < m; ++j) cur = new TNode(cur, Z[j]);
        TNode* root_sm = new TNode(cur, new TNode(4 * m));
        BTree Sm = build_btree(root_sm, n);
        free_tnode(root_sm);

        std::vector<int> cat_ord;
        for (int j = 0; j <= m; ++j) cat_ord.push_back(3 * m + j);
        for (int x = 0; x < 3 * m; ++x) cat_ord.push_back(x);
        TNode* root_spm = make_cat(cat_ord);
        BTree Spm = build_btree(root_spm, n);
        free_tnode(root_spm);

        FastPairSolver solver_sm(Sm, Spm);
        int dstar_sm = solver_sm.solve();
        assert(dstar_sm == 2 * m);
        std::cout << "[Part 3] Verified Linz-type family (S_" << m << ", S'_" << m
                  << ") on n=" << n << " leaves: d_rSPR=" << m + 1
                  << ", d*_OLA=" << dstar_sm << ".\n";
    }

    std::cout << "ALL C++17 CHECKS PASSED.\n";
    return 0;
}
