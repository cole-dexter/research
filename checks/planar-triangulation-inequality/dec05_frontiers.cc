// Independent arithmetic audit for the December 3 planar triangulation manuscript.
// Compile with a C++17 compiler and -O3, with assertions enabled.
#ifdef NDEBUG
#error "This audit requires assertions."
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <limits>
#include <vector>

using Integer = long long;

int ceilingRoot(int value) {
    int root = static_cast<int>(std::sqrt(value));
    // A floating-point approximation only seeds the exact integer adjustments.
    while (root > 0 && (root - 1) * (root - 1) >= value) --root;
    while (root * root < value) ++root;
    return root;
}

std::vector<int> buildCostTable(int s, int degree, int maxMass) {
    auto charge = [=](int mass) { return std::min(degree, s - 1 + mass); };
    std::vector<int> maximumMass{0};
    for (int budget = 1; maximumMass.back() < maxMass; ++budget) {
        int best = maximumMass.back();
        for (int first = 1; first <= budget; ++first) {
            const int remainder = budget - charge(first);
            if (remainder < first) break;
            best = std::max(best, first + maximumMass[remainder]);
        }
        maximumMass.push_back(best);
    }
    std::vector<int> cost(maxMass + 1);
    for (int mass = 0; mass <= maxMass; ++mass) {
        cost[mass] = std::lower_bound(maximumMass.begin(), maximumMass.end(), mass)
                     - maximumMass.begin();
    }

    // Reconstruct the cost of each ordered composition of mass at most 15:
    // read the layers from last to first and place any required reserve after it.
    for (int mass = 1; mass <= 15; ++mass) {
        int best = std::numeric_limits<int>::max();
        for (int cuts = 0; cuts < (1 << (mass - 1)); ++cuts) {
            int run = 1;
            int budget = 0;
            for (int j = 0; j < mass; ++j) {
                if (j == mass - 1 || (cuts >> j & 1)) {
                    budget = std::max(budget, run) + charge(run);
                    run = 1;
                } else {
                    ++run;
                }
            }
            best = std::min(best, budget);
        }
        assert(best == cost[mass]);
    }
    return cost;
}

int main() {
    Integer smallPairs = 0, largePairs = 0, endpoints = 0;
    Integer insideSmall = 0, insideLarge = 0, outsideFallbacks = 0;
    Integer minimumDeterminant = std::numeric_limits<Integer>::max();
    Integer zeroDeterminants = 0;
    std::array<Integer, 140> fallbackCounts{};
    std::array<int, 6> minimizer{};
    for (int s = 2; s <= 139; ++s) {
        const int degree = s >= 8 ? 2*s - 4 : s + (s <= 3 ? 1 : 2);
        const int maxInterior = s < 8 ? 10007 : 17*s + 4;
        const auto cost = buildCostTable(s, degree, maxInterior + 300);
        for (int n = 4; n <= std::min(maxInterior, 251); ++n) {
            for (int i = 1; i <= n - 3; ++i) {
                int gain = cost[n] + cost[i] - s;
                if (n-i >= 4) gain = std::max(gain, s+n-2-3*i);
                assert(gain >= 0 && Integer(gain)*gain >= 4LL*s*(n+i-2));
                ++endpoints;
            }
        }
        for (int i = 3; i <= maxInterior; ++i) {
            // Test every j for the small terminal sizes. For larger terminals,
            // enlarge the published ranges, including a j beyond their cutoff.
            const int maxJ = s < 8 ? i-3 : std::min(i-3, 1 + 4*i/((s-2)*(s-2)));
            for (int j = 0; j <= maxJ; ++j) {
                if (s < 8) ++smallPairs; else ++largePairs;
                const bool inManuscript = s < 8
                    ? i <= 10000 && degree*degree*(j-1) < (2*s-degree)*(2*s-degree)*(i-1)
                    : s <= 127 && i >= s+3 && i <= 16*s && j*(s-2)*(s-2) < 4*i;
                if (inManuscript) {
                    if (s < 8) ++insideSmall; else ++insideLarge;
                }
                int w = ceilingRoot(4*s*(i+j-2));
                if (i-j >= 4) w = std::max(w, s+i-2-3*j);
                if (j > 0) w = std::max(w, cost[i]+cost[j]-s);
                for (int n = i+3; ; ++n) {
                    assert(n < static_cast<int>(cost.size()));
                    int x = std::max({w+2*(s+2), ceilingRoot(4*s*(n+i-2)), cost[n]+cost[i]-s});
                    if (n-i >= 4) x = std::max(x, s+n-2-3*i);
                    const Integer mixed = Integer(w)*x - 8LL*s*(i-1);
                    if (mixed >= 0) break;
                    const Integer outer = Integer(x)*x - 4LL*s*(n+i-2);
                    const Integer inner = Integer(w)*w - 4LL*s*(i+j-2);
                    assert(outer >= 0 && inner >= 0);
                    // Compute the determinant with widened multiplication.
                    const __int128 det = static_cast<__int128>(outer)*inner -
                                         static_cast<__int128>(mixed)*mixed;
                    assert(det >= 0 && det <= std::numeric_limits<Integer>::max());
                    if (det < minimumDeterminant) {
                        minimumDeterminant = static_cast<Integer>(det);
                        minimizer = {s,n,i,j,x,w};
                    }
                    ++fallbackCounts[s];
                    if (!inManuscript) ++outsideFallbacks;
                    if (det == 0) ++zeroDeterminants;
                }
            }
        }
    }
    std::printf("small pairs %lld, large pairs %lld, endpoint trials %lld\n",
                smallPairs, largePairs, endpoints);
    std::printf("in-range small pairs %lld, in-range large pairs %lld, outside fallbacks %lld\n",
                insideSmall, insideLarge, outsideFallbacks);
    std::printf("minimum scaled determinant %lld at s=%d N=%d i=%d j=%d x=%d w=%d; zero count %lld\n",
                minimumDeterminant, minimizer[0], minimizer[1], minimizer[2], minimizer[3],
                minimizer[4], minimizer[5], zeroDeterminants);
    for (int s = 2; s <= 139; ++s) {
        if (fallbackCounts[s]) std::printf("s=%d nonproduct=%lld\n", s, fallbackCounts[s]);
    }
}
