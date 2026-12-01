#include "completion.hpp"
// SplitMix64, indexed by sample number to give platform-independent samples.
uint64_t mix(uint64_t &x) {
    uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
int draw(uint64_t &x, int m) {
    return mix(x) % m;
}
Rows rows(uint64_t &f, uint64_t &d, int h, int w) {
    Rows r{};
    int left_slope = draw(f, 7) - 3, right_slope = draw(f, 7) - 3, left_divisor = draw(f, 3) + 1,
        right_divisor = draw(f, 3) + 1, apex = draw(f, h + 1), bulge = draw(f, 4),
        direction = draw(f, 2), z = draw(f, 3), mode = draw(d, 10), phase = draw(d, 4),
        mod = 2 + draw(d, 2);
    int changed_row = draw(d, h + 1), side = draw(d, 4), delta = draw(d, 3) - 1;
    int l[6], m[6], off = 100;
    for (int y = 0; y <= h; y++) {
        int bow = bulge * min(y, h - y) / 2;
        l[y] = left_slope * y / left_divisor - (direction ? bow : 0) +
               (z == 0 ? abs(apex - y) / 2 : 0);
        m[y] = max(l[y] + 1, w - 1 + right_slope * y / right_divisor + (direction ? 0 : bow) -
                                 (z == 1 ? abs(apex - y) : 0));
        if (y == changed_row) {
            if (side < 2) {
                l[y] = min(m[y], l[y] + delta);
            } else {
                m[y] = max(l[y], m[y] + delta);
            }
        }
        off = min(off, l[y]);
    }
    for (int y = 0; y <= h; y++) {
        if (m[y] - off >= 31) {
            return {};
        }
    }
    for (int y = 0; y <= h; y++) {
        for (int x = l[y]; x <= m[y]; x++) {
            int column = x - off;
            bool keep;
            switch (mode) {
            case 0:
                keep = true;
                break;
            case 1:
                keep = (column + y + phase) % mod != 0;
                break;
            case 2:
                keep = (column + 2 * y + phase) % mod != 0;
                break;
            case 3:
                keep = (column + y + phase) % mod == 0;
                break;
            case 4:
                keep = (column + phase) % mod != 0;
                break;
            case 5:
                keep = y % 2 == 0 || (column + phase) % mod == 0;
                break;
            case 6:
                keep = (column - y + phase + 30) % mod == 0;
                break;
            case 7:
                keep = y != changed_row || (column + phase) % 3 == 0;
                break;
            case 8:
                keep = (column + y + phase) % 4 < 2;
                break;
            default:
                keep = (column * column + y + phase) % 3 != 0;
                break;
            }
            if (x == l[y] || x == m[y]) {
                keep = true;
            }
            if (keep) {
                assert(column < 31);
                r[y] |= Bits(1) << column;
            }
        }
    }
    return r;
}
int main() {
    constexpr uint64_t n = 2000000;
    Census c;
    long filtered = 0;
    for (uint64_t k = 0; k < n; k++) {
        uint64_t r = k + 38714321, u = mix(r), v = (k % 3 ? u : mix(r)), d = mix(r), e = mix(r);
        int h = 2 + draw(r, 4), w = 4 + draw(r, 7),
            H = (k % 6 == 0 ? 2 + draw(r, 4) : min(5, max(2, h + draw(r, 3) - 1))),
            other_width = (k % 6 == 0 ? 4 + draw(r, 7) : max(3, w + draw(r, 5) - 2));
        auto ar = rows(u, d, h, w), br = rows(v, e, H, other_width);
        if (!ar[0] || !br[0]) {
            filtered++;
            continue;
        }
        auto a = describe(ar);
        auto b = describe(br);
        auto p = vertices(a), q = vertices(b);
        if (parallelogram(p) || parallelogram(q) || p == q || p.size() < 3 || q.size() < 3 ||
            a.num_points < 4 || b.num_points < 4) {
            filtered++;
            continue;
        }
        if (a.triangles == a.num_points - 2 && b.triangles == b.num_points - 2) {
            filtered++;
            continue;
        }
        check_completions(a, b, c);
    }
    cout << "structured indexed samples " << n << " excluded before search " << filtered << endl;
    report(c);
}
