#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Bits = uint64_t;
using Rows = array<Bits, 12>;
int leftmost(Bits a) {
    return countr_zero(a);
}
int rightmost(Bits a) {
    return 63 - countl_zero(a);
}
Bits interval(int l, int r) {
    return r < l ? 0 : ((Bits(1) << (r - l + 1)) - 1) << l;
}
int point_count(const Rows &s) {
    int n = 0;
    for (auto x : s) {
        n += popcount(x);
    }
    return n;
}
// A bit at x in row y denotes the point (x,y). The bottom row is nonempty.
struct Shape {
    Rows rows{}, inside{}, edge{};
    int height = 0, num_points = 0, triangles = 0;
};
Shape describe(Rows s) {
    Shape a;
    a.rows = s;
    a.num_points = point_count(s);
    int H = 11;
    while (H && !s[H]) {
        --H;
    }
    a.height = H;
    for (int i = 0; i <= H; i++) {
        if (i == 0 || i == H) {
            if (s[i]) {
                a.edge[i] = interval(leftmost(s[i]), rightmost(s[i]));
            }
            continue;
        }
        // Intersect each segment of occupied row extremes with height i.
        // The outermost such rational endpoints give the convex-hull slice.
        int left_num = 10000, left_den = 1, right_num = -10000, right_den = 1;
        if (s[i]) {
            left_num = leftmost(s[i]);
            right_num = rightmost(s[i]);
        }
        for (int j = 0; j < i; j++) {
            if (s[j]) {
                for (int k = i + 1; k <= H; k++) {
                    if (s[k]) {
                        int u = (k - i) * leftmost(s[j]) + (i - j) * leftmost(s[k]),
                            v = (k - i) * rightmost(s[j]) + (i - j) * rightmost(s[k]), d = k - j;
                        if (u * left_den < left_num * d) {
                            left_num = u;
                            left_den = d;
                        }
                        if (v * right_den > right_num * d) {
                            right_num = v;
                            right_den = d;
                        }
                    }
                }
            }
        }
        assert(left_num >= 0 && right_num >= 0);
        if (left_num % left_den == 0) {
            a.edge[i] |= Bits(1) << (left_num / left_den);
        }
        if (right_num % right_den == 0) {
            a.edge[i] |= Bits(1) << (right_num / right_den);
        }
        a.inside[i] =
            interval(left_num / left_den + 1, (right_num + right_den - 1) / right_den - 1);
    }
    int b = 0;
    for (int i = 0; i <= H; i++) {
        b += popcount(s[i] & a.edge[i]);
    }
    a.triangles = 2 * a.num_points - b - 2;
    return a;
}
Rows sumset(const Shape &a, const Shape &b) {
    Rows c{};
    for (int i = 0; i <= a.height; i++) {
        for (Bits z = a.rows[i]; z; z &= z - 1) {
            int x = leftmost(z);
            for (int j = 0; j <= b.height; j++) {
                c[i + j] |= b.rows[j] << x;
            }
        }
    }
    return c;
}
using Point = pair<int, int>;
vector<Point> possible_additions(const Shape &a, const Shape &b, const Rows &c) {
    vector<Point> v;
    for (int i = 1; i < a.height; i++) {
        for (Bits z = a.inside[i] & ~a.rows[i]; z; z &= z - 1) {
            int x = leftmost(z);
            bool ok = true;
            for (int j = 0; j <= b.height; j++) {
                if ((b.rows[j] << x) & ~c[i + j]) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                v.emplace_back(x, i);
            }
        }
    }
    return v;
}
void insert(Rows &r, Point p) {
    r[p.second] |= Bits(1) << p.first;
}
void print_points(const Rows &r) {
    for (int i = 0; i < 12; i++) {
        for (Bits v = r[i]; v; v &= v - 1) {
            cout << " (" << leftmost(v) << "," << i << ")";
        }
    }
}
int cross(Point a, Point b, Point c) {
    return (b.first - a.first) * (c.second - a.second) -
           (b.second - a.second) * (c.first - a.first);
}
vector<Point> vertices(const Shape &s) {
    vector<Point> p;
    for (int y = 0; y <= s.height; y++) {
        if (s.rows[y]) {
            p.emplace_back(leftmost(s.rows[y]), y);
            if (leftmost(s.rows[y]) != rightmost(s.rows[y])) {
                p.emplace_back(rightmost(s.rows[y]), y);
            }
        }
    }
    sort(p.begin(), p.end());
    vector<Point> a, b;
    for (auto v : p) {
        while (a.size() > 1 && cross(a[a.size() - 2], a.back(), v) <= 0) {
            a.pop_back();
        }
        a.push_back(v);
    }
    reverse(p.begin(), p.end());
    for (auto v : p) {
        while (b.size() > 1 && cross(b[b.size() - 2], b.back(), v) <= 0) {
            b.pop_back();
        }
        b.push_back(v);
    }
    a.pop_back();
    b.pop_back();
    a.insert(a.end(), b.begin(), b.end());
    return a;
}
bool parallelogram(const vector<Point> &p) {
    return p.size() == 4 && p[0].first + p[2].first == p[1].first + p[3].first &&
           p[0].second + p[2].second == p[1].second + p[3].second;
}
