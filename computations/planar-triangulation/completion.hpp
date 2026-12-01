#pragma once
#include "geometry.hpp"
struct Census {
    long seeds = 0, checked = 0, improved = 0, equal = 0, conflicts = 0, multi = 0;
    long best = LONG_MAX;
    double rel = 1e9;
    Rows a{}, b{};
    int left_count = 0, right_count = 0, sum_count = 0;
};
void check_completions(const Shape &a, const Shape &b, Census &c) {
    ++c.seeds;
    Rows S = sumset(a, b);
    auto hull = describe(S);
    int z = hull.triangles;
    auto left_options = possible_additions(a, b, S), right_options = possible_additions(b, a, S);
    bool swapSides = left_options.size() > right_options.size();
    if (swapSides) {
        swap(left_options, right_options);
    }
    auto &left = swapSides ? b : a;
    auto &right = swapSides ? a : b;
    // Two proposed interior additions conflict exactly when their sum lies outside S.
    vector<Point> left_free, right_free, left_conflicts, right_conflicts;
    c.improved += !left_options.empty() || !right_options.empty();
    auto conflict = [&](Point p, Point q) {
        return !(S[p.second + q.second] & (Bits(1) << (p.first + q.first)));
    };
    for (auto p : left_options) {
        bool hit = false;
        for (auto q : right_options) {
            hit |= conflict(p, q);
        }
        (hit ? left_conflicts : left_free).push_back(p);
    }
    for (auto q : right_options) {
        bool hit = false;
        for (auto p : left_options) {
            hit |= conflict(p, q);
        }
        (hit ? right_conflicts : right_free).push_back(q);
    }
    if (left_conflicts.size() >= 22 || right_conflicts.size() >= 63) {
        cerr << "conflict family too large\n";
        abort();
    }
    c.conflicts += !left_conflicts.empty();
    c.multi += left_conflicts.size() > 1;
    vector<Bits> incompatible;
    for (auto p : left_conflicts) {
        Bits m = 0;
        for (int j = 0; j < (int)right_conflicts.size(); j++) {
            if (conflict(p, right_conflicts[j])) {
                m |= Bits(1) << j;
            }
        }
        incompatible.push_back(m);
    }
    // For each subset on the first side, all compatible points on the other
    // side maximize its triangle count while leaving the original sumset fixed.
    for (Bits pick = 0; pick < (Bits(1) << left_conflicts.size()); pick++) {
        Bits forbidden = 0;
        for (Bits h = pick; h; h &= h - 1) {
            forbidden |= incompatible[leftmost(h)];
        }
        int i = left.triangles + 2 * (left_free.size() + popcount(pick)),
            j = right.triangles +
                2 * (right_free.size() + right_conflicts.size() - popcount(forbidden));
        int64_t d = z - i - j;
        int64_t margin = d < 0 ? -1 : d * d - int64_t(4) * i * j;
        ++c.checked;
        c.equal += margin == 0;
        if (margin == 0) {
            Rows ar = left.rows, br = right.rows;
            for (auto pt : left_free) {
                insert(ar, pt);
            }
            for (auto pt : right_free) {
                insert(br, pt);
            }
            for (int k = 0; k < (int)left_conflicts.size(); k++) {
                if ((pick >> k) & 1) {
                    insert(ar, left_conflicts[k]);
                }
            }
            for (int k = 0; k < (int)right_conflicts.size(); k++) {
                if (!((forbidden >> k) & 1)) {
                    insert(br, right_conflicts[k]);
                }
            }
            for (auto r : ar) {
                cerr << r << ' ';
            }
            for (auto r : br) {
                cerr << r << ' ';
            }
            cerr << '\n';
        }
        double v = double(z) / pow(sqrt(double(i)) + sqrt(double(j)), 2) - 1;
        if (margin < 0 || (margin > 0 && v < c.rel - 1e-14)) {
            c.rel = v;
            c.best = margin;
            c.left_count = i;
            c.right_count = j;
            c.sum_count = z;
            c.a = left.rows;
            c.b = right.rows;
            for (auto p : left_free) {
                insert(c.a, p);
            }
            for (auto q : right_free) {
                insert(c.b, q);
            }
            for (int k = 0; k < (int)left_conflicts.size(); k++) {
                if ((pick >> k) & 1) {
                    insert(c.a, left_conflicts[k]);
                }
            }
            for (int k = 0; k < (int)right_conflicts.size(); k++) {
                if (!((forbidden >> k) & 1)) {
                    insert(c.b, right_conflicts[k]);
                }
            }
            if (margin < 0) {
                cout << "VIOLATION ";
                print_points(c.a);
                cout << " B";
                print_points(c.b);
                cout << endl;
                exit(1);
            }
        }
    }
}
void report(Census &c) {
    cout << "seeds " << c.seeds << " completed-pairs " << c.checked << " admitting-additions "
         << c.improved << " conflicts " << c.conflicts << " multi " << c.multi << " equal "
         << c.equal << " closest-positive-relative " << setprecision(12) << c.rel
         << " signed-integer-margin " << c.best << " T " << c.left_count << " " << c.right_count
         << " " << c.sum_count << "\nA";
    print_points(c.a);
    cout << "\nB";
    print_points(c.b);
    cout << endl;
}
