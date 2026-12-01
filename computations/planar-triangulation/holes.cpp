#include "completion.hpp"
Rows translate_rows(Rows r) {
    int i = 0;
    while (i < 12 && !r[i]) {
        i++;
    }
    Rows z{};
    for (int j = i; j < 12; j++) {
        z[j - i] = r[j];
    }
    return z;
}
vector<Point> points(const Rows &r) {
    vector<Point> a;
    for (int y = 0; y < 12; y++) {
        for (Bits w = r[y]; w; w &= w - 1) {
            a.emplace_back(leftmost(w), y);
        }
    }
    return a;
}
Rows lattice_triangle(int base, int ax, int h, int scale) {
    Rows r{};
    for (int i = 0; i <= h * scale; i++) {
        int l = (ax * i + h - 1) / h, rr = (base * h * scale + (ax - base) * i) / h;
        if (l <= rr) {
            r[i] = interval(l, rr);
        }
    }
    return r;
}
int main() {
    constexpr int max_representations = 5;
    Census c;
    long dilates = 0, designs = 0, rejected = 0;
    for (int base = 1; base <= 8; base++) {
        for (int ax = 0; ax <= 9; ax++) {
            for (int h = 2; h <= 5; h++) {
                for (int scale = 1; h * (scale + 1) <= 10; scale++) {
                    Rows L = lattice_triangle(base, ax, h, 1),
                         R = lattice_triangle(base, ax, h, scale);
                    auto lpts = points(L), rpts = points(R);
                    if (min(lpts.size(), rpts.size()) < 4) {
                        continue;
                    }
                    vector<vector<pair<int, int>>> representations(11 * 64);
                    for (int i = 0; i < (int)lpts.size(); i++) {
                        for (int j = 0; j < (int)rpts.size(); j++) {
                            representations[(lpts[i].second + rpts[j].second) * 64 + lpts[i].first +
                                            rpts[j].first]
                                .push_back({i, j});
                        }
                    }
                    vector<int> sites;
                    for (int z = 0; z < (int)representations.size(); z++) {
                        if (!representations[z].empty() &&
                            (int)representations[z].size() <= max_representations) {
                            sites.push_back(z);
                        }
                    }
                    dilates++;
                    for (int aa = 0; aa < (int)sites.size(); aa++) {
                        for (int bb = aa; bb < (int)sites.size(); bb++) {
                            int p = sites[aa], q = sites[bb];
                            if (p != q && (abs(p / 64 - q / 64) + abs(p % 64 - q % 64) > 2)) {
                                continue;
                            }
                            vector<pair<int, int>> edges = representations[p];
                            if (p != q) {
                                edges.insert(edges.end(), representations[q].begin(),
                                             representations[q].end());
                            }
                            if (edges.size() > 9) {
                                continue;
                            }
                            ++designs;
                            // Select an endpoint to remove from each representation of the
                            // forbidden sums.
                            for (int choice = 0; choice < (1 << edges.size()); choice++) {
                                Rows lr = L, rr = R;
                                for (int i = 0; i < (int)edges.size(); i++) {
                                    bool take = choice >> i & 1;
                                    auto [x, y] =
                                        take ? lpts[edges[i].first] : rpts[edges[i].second];
                                    (take ? lr : rr)[y] &= ~(Bits(1) << x);
                                }
                                if (point_count(lr) < 4 || point_count(rr) < 4) {
                                    continue;
                                }
                                auto A = describe(translate_rows(lr)),
                                     B = describe(translate_rows(rr));
                                auto hp = vertices(A), hq = vertices(B);
                                if (hp.size() < 3 || hq.size() < 3 || parallelogram(hp) ||
                                    parallelogram(hq) || hp == hq ||
                                    (A.triangles == A.num_points - 2 &&
                                     B.triangles == B.num_points - 2)) {
                                    rejected++;
                                    continue;
                                }
                                check_completions(A, B, c);
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "base-polygon dilation pairs " << dilates << " forbidden designs " << designs
         << " shape-filter drops " << rejected << "\n";
    report(c);
}
