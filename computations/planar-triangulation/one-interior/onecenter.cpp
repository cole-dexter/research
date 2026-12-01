#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>

using Board = std::uint32_t;
using SumBoard = std::uint64_t;
constexpr int side = 4;
constexpr int sites = side * side;
constexpr Board board_count = Board{1} << sites;

struct Point { int x, y; };

Point point_at(int index) { return {index % side, index / side}; }
bool occupied(Board board, int index) { return ((board >> index) & 1u) != 0; }

int orientation(Point a, Point b, Point c) {
    return (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x);
}

int interior_count(Board board) {
    int count = 0;
    for (int i = 0; i < sites; ++i) {
        if (!occupied(board, i)) continue;
        bool interior = true;
        for (int j = 0; j < sites && interior; ++j) {
            if (i == j || !occupied(board, j)) continue;
            bool left = false, right = false;
            for (int k = 0; k < sites; ++k) {
                if (!occupied(board, k)) continue;
                int turn = orientation(point_at(i), point_at(j), point_at(k));
                left = left || turn > 0;
                right = right || turn < 0;
            }
            // A supporting line through two selected points witnesses a boundary point.
            interior = left && right;
        }
        count += interior;
    }
    return count;
}

Board canonical_board(Board board) {
    Board best = board;
    for (int symmetry = 0; symmetry < 8; ++symmetry) {
        std::array<Point, sites> points{};
        int count = 0, min_x = side, min_y = side;
        for (int i = 0; i < sites; ++i) {
            if (!occupied(board, i)) continue;
            Point p = point_at(i);
            if (symmetry & 1) std::swap(p.x, p.y);
            if (symmetry & 2) p.x = side - 1 - p.x;
            if (symmetry & 4) p.y = side - 1 - p.y;
            points[count++] = p;
            min_x = std::min(min_x, p.x);
            min_y = std::min(min_y, p.y);
        }
        Board normalized = 0;
        for (int i = 0; i < count; ++i) {
            Point p = points[i];
            normalized |= Board{1} << ((p.x - min_x) + side * (p.y - min_y));
        }
        best = std::min(best, normalized);
    }
    return best;
}

int sum_index(int site) {
    Point p = point_at(site);
    return p.x + 8 * p.y;
}

int main() {
    static std::array<SumBoard, board_count> sums{};
    std::uint64_t representatives = 0, pairs = 0, equalities = 0, nonsingleton_equalities = 0;
    int least_positive = std::numeric_limits<int>::max();
    for (Board b = 1; b < board_count; ++b) {
        int t = std::popcount(b) - 1;
        if (t < 4 || b != canonical_board(b) || interior_count(b) != 1) continue;
        ++representatives;
        SumBoard expanded = 0;
        for (int j = 0; j < sites; ++j)
            if (occupied(b, j)) expanded |= SumBoard{1} << sum_index(j);
        std::array<SumBoard, sites> translates{};
        for (int j = 0; j < sites; ++j) translates[j] = expanded << sum_index(j);

        for (Board s = 1; s < board_count; ++s) {
            Board remainder = s & (s - 1);
            sums[s] = sums[remainder] | translates[std::countr_zero(s)];
            int n = std::popcount(s), g = std::popcount(sums[s]) - n;
            int slack = g * g - t * g + 2 * t - 2 * t * n;
            ++pairs;
            if (slack < 0) {
                std::cerr << "Counterexample: B=" << b << " S=" << s
                          << " n=" << n << " t=" << t << " g=" << g
                          << " slack=" << slack << '\n';
                return 1;
            }
            if (slack == 0) {
                ++equalities;
                if (n > 1) ++nonsingleton_equalities;
            } else {
                least_positive = std::min(least_positive, slack);
            }
        }
    }
    std::cout << "Representatives B: " << representatives << "\nPairs checked: " << pairs
              << "\nEqualities: " << equalities << "\nEqualities with |S| > 1: "
              << nonsingleton_equalities << "\nLeast positive slack: " << least_positive << '\n';
}
